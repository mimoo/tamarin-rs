// Currently GPL 3.0; see README.md for licensing details.

//! Stateful interactive proof-tree engine for `tamarin-rs session`.
//!
//! Keeps one closed theory and [`ProverSession`] (built with
//! [`SysRetention::KeepAll`]) alive across short-lived CLI calls so an agent
//! can inspect open obligations, step individual proof nodes (including
//! parallel batches over Rayon + pooled Maude), graft bounded autoprove
//! subtrees, checkpoint/rollback, and export a closed `.spthy` theory for
//! independent replay under `tamarin-prover`.
//!
//! Node IDs (`n0`, `n1`, ...) are session-global and strictly monotonic across
//! `submit`, `auto`, `reset`, and `rollback`, stored in a parallel [`IdTree`]
//! so `tamarin_theory::ProofNode` stays completely untouched.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use rayon::prelude::*;

use tamarin_server::theory_loader::ClosedTheoryLoad;
use tamarin_theory::constraint::solver::context::ProofContext;
use tamarin_theory::constraint::solver::proof_method::{
    exec_proof_method, is_applicable_for_display, is_finished, ProofMethod,
};
use tamarin_theory::constraint::solver::search::{
    candidate_methods_with_expl, deadline_reached, node_status_of, proof_status, rollup_status,
    DeadlineGuard, NodeStatus, ProofAnnotation, ProofDeadlineGuard, ProofNode, ProofStatus,
    SysRetention,
};
use tamarin_theory::constraint::system::System;
use tamarin_theory::pretty_formula::pretty_guarded_rendered;
use tamarin_theory::pretty_system::pretty_non_graph_system;
use tamarin_theory::pretty_theory::{
    format_wf_block, pretty_closed_theory, pretty_goal, pretty_proof_body, pretty_proof_method_doc,
    BuildInfo, ProvedLemma,
};
use tamarin_theory::prove::{
    check_and_extend_lemma_in_session, prove_system_in_session_with_options, CliHeuristic,
    ProverSession, ProverSessionOptions, SearchOptions,
};
use tamarin_theory::theory::TraceQuantifier;

use crate::run::show_proof_status;
use crate::session::protocol::{
    AutoInfo, AutoTargetOutcome, CheckpointInfo, ChildOutcome, FrontierInfo, FrontierRow,
    HistoryEntry, LemmaOverview, MethodRow, MethodsInfo, NodeRow, NodesInfo, Request, ResetInfo,
    Response, ResponsePayload, ShowInfo, StatusInfo, StepOutcome, SubmitAutoInfo,
    SubmitAutoTargetOutcome, SubmitInfo, SubmitPair,
};

/// Default total wall-clock budget (seconds) for `session auto` when the
/// caller provides neither `--depth` nor `--timeout`.
pub(crate) const DEFAULT_AUTO_TIMEOUT_SECS: u64 = 30;

/// Default limits for `session submit-auto`.
pub(crate) const DEFAULT_SUBMIT_AUTO_MAX_STEPS: usize = 64;
pub(crate) const DEFAULT_SUBMIT_AUTO_MAX_DEPTH: usize = 16;
pub(crate) const DEFAULT_SUBMIT_AUTO_TIMEOUT_SECS: u64 = 30;

const INVALID_STEP_REASON: &str = "invalid proof step encountered";
const UNHANDLED_CASE_REASON: &str = "unhandled case";

/// Parallel ID mirror of a lemma's checked [`ProofNode`] tree.
///
/// Only checked nodes receive IDs; unchecked subtrees parked beneath an
/// `invalid_step` node are never assigned IDs and never descended into.
#[derive(Debug, Clone)]
struct IdTree {
    id: u64,
    children: BTreeMap<String, IdTree>,
}

struct LemmaState {
    root: ProofNode,
    id_tree: IdTree,
    checkpoints: BTreeMap<String, (ProofNode, IdTree)>,
}

pub(crate) struct SessionEngine {
    input_file: String,
    closed: ClosedTheoryLoad,
    build_info: BuildInfo,
    oracle_only: bool,
    session: ProverSession,
    lemmas: BTreeMap<String, LemmaState>,
    active_lemma: String,
    next_id: u64,
    /// Session-global node ID -> `(lemma_name, path)` for every live checked node.
    id_index: BTreeMap<u64, (String, Vec<String>)>,
    history: Vec<HistoryEntry>,
}

impl SessionEngine {
    pub(crate) fn new(
        input_file: String,
        closed: ClosedTheoryLoad,
        build_info: BuildInfo,
        cli_heuristic: CliHeuristic,
        parameters: tamarin_theory::constraint::solver::sources::IntegerParameters,
        initial_lemma: Option<&str>,
    ) -> Result<Self, String> {
        let oracle_only = cli_heuristic.oracle_only;
        let session = ProverSession::build(
            &closed.theory,
            closed.maude.clone(),
            ProverSessionOptions {
                maude_pool: closed.maude_pool.clone(),
                cli_heuristic,
                cut: closed.cut,
                ndc_cache: Some(closed.ndc_cache.clone()),
                parameters,
                // Keep every intermediate system so `show`, `methods`, `submit`,
                // and `reset` continue to work on nodes produced by `auto`.
                sys_retention: SysRetention::KeepAll,
                show_saturation_steps: true,
            },
        )
        .map_err(|e| format!("failed to build prover session: {e}"))?;

        let lemma_names: Vec<String> = closed.theory.lemmas().map(|l| l.name.clone()).collect();
        if lemma_names.is_empty() {
            return Err("theory contains no lemmas".to_string());
        }
        let active_lemma = match initial_lemma {
            Some(name) => {
                if lemma_names.iter().any(|n| n == name) {
                    name.to_string()
                } else {
                    return Err(format!(
                        "unknown lemma {name:?}; available: {}",
                        lemma_names.join(", ")
                    ));
                }
            }
            None => lemma_names[0].clone(),
        };

        let mut engine = Self {
            input_file,
            closed,
            build_info,
            oracle_only,
            session,
            lemmas: BTreeMap::new(),
            active_lemma: active_lemma.clone(),
            next_id: 0,
            id_index: BTreeMap::new(),
            history: Vec::new(),
        };
        engine.ensure_lemma_loaded(&active_lemma)?;
        Ok(engine)
    }

    /// Dispatch one RPC request. Returns `(response, should_stop)`.
    pub(crate) fn handle(&mut self, req: Request) -> (Response, bool) {
        let stop = matches!(req, Request::Stop);
        let result = match req {
            Request::Status => Ok(ResponsePayload::Status(self.status())),
            Request::SwitchLemma { lemma } => {
                self.switch_lemma(&lemma).map(ResponsePayload::Status)
            }
            Request::Frontier {
                all,
                pattern,
                regex,
                limit,
            } => self
                .frontier(all, pattern.as_deref(), regex, limit)
                .map(ResponsePayload::Frontier),
            Request::Nodes => self.nodes().map(ResponsePayload::Nodes),
            Request::Show { node } => self.show(&node).map(ResponsePayload::Show),
            Request::Methods {
                nodes,
                frontier,
                pattern,
                regex,
                first,
                limit,
            } => self
                .methods(&nodes, frontier, pattern.as_deref(), regex, first, limit)
                .map(ResponsePayload::Methods),
            Request::Submit { steps } => self.submit(&steps).map(ResponsePayload::Submit),
            Request::SubmitAuto {
                nodes,
                frontier,
                patterns,
                regex,
                max_steps,
                max_depth,
                timeout_secs,
                only_closed,
            } => self
                .submit_auto(
                    &nodes,
                    frontier,
                    &patterns,
                    regex,
                    max_steps,
                    max_depth,
                    timeout_secs,
                    only_closed,
                )
                .map(ResponsePayload::SubmitAuto),
            Request::Auto {
                nodes,
                frontier,
                depth,
                timeout_secs,
                node_timeout_secs,
                keep_partial,
            } => self
                .auto(
                    &nodes,
                    frontier,
                    depth,
                    timeout_secs,
                    node_timeout_secs,
                    keep_partial,
                )
                .map(ResponsePayload::Auto),
            Request::Reset { node } => self.reset(&node).map(ResponsePayload::Reset),
            Request::Checkpoint { name } => self.checkpoint(&name).map(ResponsePayload::Checkpoint),
            Request::Rollback { name } => self.rollback(&name).map(ResponsePayload::Checkpoint),
            Request::Export => self
                .export()
                .map(|theory_text| ResponsePayload::Export { theory_text }),
            Request::History => Ok(ResponsePayload::History {
                entries: self.history.clone(),
            }),
            Request::Stop => Ok(ResponsePayload::Stopped),
        };
        let resp = match result {
            Ok(payload) => Response::Ok { payload },
            Err(message) => Response::Err { message },
        };
        (resp, stop)
    }

    fn lemma_exists_trace(&self, name: &str) -> bool {
        self.closed
            .theory
            .lemmas()
            .find(|l| l.name == name)
            .is_some_and(|l| matches!(l.trace_quantifier, TraceQuantifier::ExistsTrace))
    }

    fn lemma_source_kind(
        &self,
        name: &str,
    ) -> Result<tamarin_theory::constraint::system::SourceKind, String> {
        self.closed
            .theory
            .lemmas()
            .find(|l| l.name == name)
            .map(|l| l.source_kind())
            .ok_or_else(|| format!("unknown lemma {name:?}"))
    }

    fn ensure_lemma_loaded(&mut self, lemma: &str) -> Result<(), String> {
        if self.lemmas.contains_key(lemma) {
            return Ok(());
        }
        if !self.closed.theory.lemmas().any(|l| l.name == lemma) {
            let names: Vec<&str> = self
                .closed
                .theory
                .lemmas()
                .map(|l| l.name.as_str())
                .collect();
            return Err(format!(
                "unknown lemma {lemma:?}; available: {}",
                names.join(", ")
            ));
        }
        let root = check_and_extend_lemma_in_session(&self.session, lemma, usize::MAX)
            .map_err(|e| format!("failed to initialize lemma {lemma:?}: {e}"))?;
        let mut path = Vec::new();
        let id_tree = self.assign_fresh_ids(lemma, &root, &mut path);
        self.lemmas.insert(
            lemma.to_string(),
            LemmaState {
                root,
                id_tree,
                checkpoints: BTreeMap::new(),
            },
        );
        Ok(())
    }

    fn alloc_id(&mut self, lemma: &str, path: &[String]) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.id_index.insert(id, (lemma.to_string(), path.to_vec()));
        id
    }

    fn assign_fresh_ids(
        &mut self,
        lemma: &str,
        node: &ProofNode,
        path: &mut Vec<String>,
    ) -> IdTree {
        let id = self.alloc_id(lemma, path);
        let mut children = BTreeMap::new();
        for (case, child) in &node.children {
            if !child.annotation.is_checked() {
                continue;
            }
            path.push(case.clone());
            let child_tree = self.assign_fresh_ids(lemma, child, path);
            path.pop();
            children.insert(case.clone(), child_tree);
        }
        IdTree { id, children }
    }

    fn evict_subtree_ids(&mut self, tree: &IdTree) -> usize {
        let mut count = 1;
        self.id_index.remove(&tree.id);
        for child in tree.children.values() {
            count += self.evict_subtree_ids(child);
        }
        count
    }

    fn rebuild_lemma_id_index(&mut self, lemma: &str) {
        self.id_index.retain(|_, (l, _)| l != lemma);
        if let Some(state) = self.lemmas.get(lemma) {
            let mut entries = Vec::new();
            let mut path = Vec::new();
            collect_id_index(&state.id_tree, &mut path, &mut entries);
            for (id, p) in entries {
                self.id_index.insert(id, (lemma.to_string(), p));
            }
        }
    }

    fn resolve_node_id(&self, raw: &str) -> Result<(u64, String, Vec<String>), String> {
        let id = parse_node_id(raw)?;
        let (lemma, path) = self
            .id_index
            .get(&id)
            .ok_or_else(|| format!("unknown or stale node id {raw:?}"))?;
        Ok((id, lemma.clone(), path.clone()))
    }

    fn status(&self) -> StatusInfo {
        let active = &self.active_lemma;
        let exists_trace = self.lemma_exists_trace(active);
        let state = self
            .lemmas
            .get(active)
            .expect("active lemma is always loaded");
        let st = proof_status(&state.root);
        let decided = is_decided(st);
        let (open_obligations, raw_open_leaves, unfinishable_leaves) =
            count_leaf_buckets(&state.root, decided);
        let proof_steps = count_proof_steps(&state.root);

        let lemmas = self
            .closed
            .theory
            .lemmas()
            .map(|l| {
                let l_exists = matches!(l.trace_quantifier, TraceQuantifier::ExistsTrace);
                if let Some(ls) = self.lemmas.get(&l.name) {
                    let lst = proof_status(&ls.root);
                    let l_decided = is_decided(lst);
                    let (open_ob, _, _) = count_leaf_buckets(&ls.root, l_decided);
                    LemmaOverview {
                        name: l.name.clone(),
                        quantifier: quantifier_label(l_exists).to_string(),
                        loaded: true,
                        verdict: show_proof_status(l_exists, lst).to_string(),
                        open_obligations: open_ob,
                        proof_steps: count_proof_steps(&ls.root),
                        active: l.name == *active,
                    }
                } else {
                    LemmaOverview {
                        name: l.name.clone(),
                        quantifier: quantifier_label(l_exists).to_string(),
                        loaded: false,
                        verdict: if l.proof.is_some() {
                            "stored (not loaded)".to_string()
                        } else {
                            "unproven (not loaded)".to_string()
                        },
                        open_obligations: 0,
                        proof_steps: 0,
                        active: l.name == *active,
                    }
                }
            })
            .collect();

        StatusInfo {
            theory: self.closed.theory.name.clone(),
            input_file: self.input_file.clone(),
            active_lemma: active.clone(),
            quantifier: quantifier_label(exists_trace).to_string(),
            verdict: show_proof_status(exists_trace, st).to_string(),
            decided,
            open_obligations,
            raw_open_leaves,
            unfinishable_leaves,
            proof_steps,
            checkpoints: state.checkpoints.keys().cloned().collect(),
            history_len: self.history.len(),
            lemmas,
        }
    }

    fn switch_lemma(&mut self, lemma: &str) -> Result<StatusInfo, String> {
        self.ensure_lemma_loaded(lemma)?;
        self.active_lemma = lemma.to_string();
        Ok(self.status())
    }

    fn frontier(
        &self,
        all: bool,
        pattern: Option<&str>,
        use_regex: bool,
        limit: Option<usize>,
    ) -> Result<FrontierInfo, String> {
        let matcher = match pattern {
            Some(p) => Some(CompiledPattern::compile(p, use_regex)?),
            None => None,
        };
        let lemma = &self.active_lemma;
        let exists_trace = self.lemma_exists_trace(lemma);
        let state = self
            .lemmas
            .get(lemma)
            .expect("active lemma is always loaded");
        let st = proof_status(&state.root);
        let decided = is_decided(st);
        let (_, _, unfinishable_leaves) = count_leaf_buckets(&state.root, decided);

        let mut rows = Vec::new();
        let mut path = Vec::new();
        collect_frontier(
            &state.root,
            &state.id_tree,
            decided && !all,
            &mut path,
            &mut rows,
        );

        if let Some(m) = &matcher {
            rows.retain(|r| m.matches(&r.branch));
        }
        let total_rows = rows.len();
        if let Some(cap) = limit {
            rows.truncate(cap);
        }

        Ok(FrontierInfo {
            lemma: lemma.clone(),
            quantifier: quantifier_label(exists_trace).to_string(),
            verdict: show_proof_status(exists_trace, st).to_string(),
            decided,
            unfinishable_leaves,
            total_rows,
            rows,
        })
    }

    fn nodes(&self) -> Result<NodesInfo, String> {
        let lemma = &self.active_lemma;
        let exists_trace = self.lemma_exists_trace(lemma);
        let state = self
            .lemmas
            .get(lemma)
            .expect("active lemma is always loaded");
        let st = proof_status(&state.root);
        let mut rows = Vec::new();
        let mut path = Vec::new();
        collect_nodes(&state.root, &state.id_tree, None, &mut path, &mut rows);
        Ok(NodesInfo {
            lemma: lemma.clone(),
            verdict: show_proof_status(exists_trace, st).to_string(),
            rows,
        })
    }

    fn show(&self, raw_id: &str) -> Result<ShowInfo, String> {
        let (id, lemma, path) = self.resolve_node_id(raw_id)?;
        let state = self
            .lemmas
            .get(&lemma)
            .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
        let node = navigate_at(&state.root, &path)
            .ok_or_else(|| format!("stale node {raw_id:?} (not found in tree)"))?;
        let sys = node
            .annotation
            .system()
            .ok_or_else(|| format!("node {raw_id:?} has no annotated constraint system"))?;

        let ctx = self
            .session
            .context_for_lemma(&lemma)
            .map_err(|e| format!("proof context: {e}"))?;
        let ranked = ranked_applicable_methods(&ctx, sys, path.len())?;
        let node_label = format_node_id(id);
        let applicable_methods: Vec<MethodRow> = ranked
            .iter()
            .enumerate()
            .map(|(idx, (method, expl))| MethodRow {
                node: node_label.clone(),
                idx,
                method: pretty_proof_method_doc(method).render(),
                explanation: expl.clone(),
            })
            .collect();

        let formulas = formulas_of(sys);
        let open_goals = open_goals_of(sys);
        let constraint_system = pretty_non_graph_system(sys);
        let branch = display_branch(&path);
        Ok(ShowInfo {
            id: node_label,
            lemma,
            depth: path.len(),
            branch,
            path,
            status: format_node_status(node.status).to_string(),
            applied: pretty_proof_method_doc(&node.method).render(),
            open: is_open_obligation(node),
            formulas,
            open_goals,
            applicable_methods,
            constraint_system,
        })
    }

    fn methods(
        &self,
        nodes: &[String],
        use_frontier: bool,
        pattern: Option<&str>,
        use_regex: bool,
        first_only: bool,
        limit: Option<usize>,
    ) -> Result<MethodsInfo, String> {
        let matcher = match pattern {
            Some(p) => Some(CompiledPattern::compile(p, use_regex)?),
            None => None,
        };

        let target_ids = self.resolve_targets(nodes, use_frontier)?;
        let mut rows = Vec::new();
        let mut total_rows = 0usize;
        for raw_id in &target_ids {
            let (id, lemma, path) = self.resolve_node_id(raw_id)?;
            let state = self
                .lemmas
                .get(&lemma)
                .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
            let node =
                navigate_at(&state.root, &path).ok_or_else(|| format!("stale node {raw_id:?}"))?;
            let sys = node
                .annotation
                .system()
                .ok_or_else(|| format!("node {raw_id:?} has no annotated constraint system"))?;
            let ctx = self
                .session
                .context_for_lemma(&lemma)
                .map_err(|e| format!("proof context: {e}"))?;
            let ranked = ranked_applicable_methods(&ctx, sys, path.len())?;
            let node_label = format_node_id(id);
            for (idx, (method, expl)) in ranked.iter().enumerate() {
                let label = pretty_proof_method_doc(method).render();
                if let Some(m) = &matcher
                    && !m.matches(&label)
                {
                    continue;
                }
                total_rows += 1;
                if limit.is_none_or(|cap| rows.len() < cap) {
                    rows.push(MethodRow {
                        node: node_label.clone(),
                        idx,
                        method: label,
                        explanation: expl.clone(),
                    });
                }
                if first_only {
                    break;
                }
            }
        }

        Ok(MethodsInfo {
            lemma: self.active_lemma.clone(),
            total_rows,
            rows,
        })
    }

    fn submit(&mut self, steps: &[SubmitPair]) -> Result<SubmitInfo, String> {
        if steps.is_empty() {
            return Err("submit requires at least one <node>:<idx> pair".to_string());
        }

        // Snapshot and validate every requested step up front, rejecting
        // duplicate node IDs within one batch.
        let mut seen_ids = BTreeSet::new();
        let mut affected_lemmas = BTreeSet::new();

        struct PreparedStep {
            id: u64,
            node_label: String,
            lemma: String,
            path: Vec<String>,
            sys: System,
            method: ProofMethod,
            method_label: String,
        }

        let mut prepared = Vec::with_capacity(steps.len());
        for pair in steps {
            let (id, lemma, path) = self.resolve_node_id(&pair.node)?;
            if !seen_ids.insert(id) {
                return Err(format!(
                    "duplicate target node {} in the same submit batch",
                    pair.node
                ));
            }
            let state = self
                .lemmas
                .get(&lemma)
                .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
            let node = navigate_at(&state.root, &path)
                .ok_or_else(|| format!("stale node {:?}", pair.node))?;
            if !is_open_obligation(node) {
                return Err(format!(
                    "node {} is not an open obligation (status: {}, method: {})",
                    pair.node,
                    format_node_status(node.status),
                    pretty_proof_method_doc(&node.method).render()
                ));
            }
            let sys = node
                .annotation
                .system()
                .ok_or_else(|| format!("node {} has no annotated constraint system", pair.node))?
                .clone();
            let ctx = self
                .session
                .context_for_lemma(&lemma)
                .map_err(|e| format!("proof context: {e}"))?;
            let ranked = ranked_applicable_methods(&ctx, &sys, path.len())?;
            let Some((method, _)) = ranked.into_iter().nth(pair.index) else {
                return Err(format!(
                    "method index {} out of range for node {} (run `methods {}`)",
                    pair.index, pair.node, pair.node
                ));
            };
            if matches!(method, ProofMethod::Sorry(_)) {
                return Err(format!(
                    "refusing to submit a `sorry` method at {} index {}",
                    pair.node, pair.index
                ));
            }
            let method_label = pretty_proof_method_doc(&method).render();
            affected_lemmas.insert(lemma.clone());
            prepared.push(PreparedStep {
                id,
                node_label: format_node_id(id),
                lemma,
                path,
                sys,
                method,
                method_label,
            });
        }

        // Pre-warm source caches on the caller thread before parallel Rayon
        // execution so workers never block inside `SourceSlot` while holding
        // or contending for Maude processes.
        for lemma in &affected_lemmas {
            let kind = self.lemma_source_kind(lemma)?;
            self.session
                .context_for_sources(kind)
                .map_err(|e| format!("source precomputation for {lemma:?}: {e}"))?;
        }

        // Compute all proof steps in parallel against immutable `System` clones.
        let session = &self.session;
        let maude_pool = self.closed.maude_pool.clone();
        let computed: Vec<Result<(PreparedStep, NodeStatus, BTreeMap<String, ProofNode>), String>> =
            prepared
                .into_par_iter()
                .map(|step| {
                    let base_ctx = session
                        .context_for_lemma(&step.lemma)
                        .map_err(|e| format!("proof context: {e}"))?;
                    // Use a ready pooled Maude if available, falling back to the
                    // primary handle so Rayon workers never deadlock on `acquire()`.
                    let lease = maude_pool
                        .as_ref()
                        .and_then(|pool| pool.try_acquire_ready());
                    let worker_ctx = match &lease {
                        Some(l) => base_ctx.with_swapped_maude(l.handle().clone()),
                        None => base_ctx,
                    };
                    let cases = exec_proof_method(&worker_ctx, &step.method, &step.sys)
                        .map_err(|e| format!("exec method on {}: {e}", step.node_label))?
                        .ok_or_else(|| {
                            format!(
                                "method {} is not applicable at {}",
                                step.method_label, step.node_label
                            )
                        })?;
                    let (status, children) = build_children(&worker_ctx, &step.method, cases)?
                        .ok_or_else(|| "step interrupted by deadline".to_string())?;
                    drop(worker_ctx);
                    drop(lease);
                    Ok((step, status, children))
                })
                .collect();

        // Commit sequentially with optimistic validation (Canopy Algorithm 1).
        let mut results = Vec::with_capacity(computed.len());
        let mut last_lemma = self.active_lemma.clone();
        for item in computed {
            let (step, status, children) = item?;
            last_lemma = step.lemma.clone();

            // Optimistic re-check: node still exists at the same path and is still open.
            let still_valid = self
                .id_index
                .get(&step.id)
                .is_some_and(|(l, p)| l == &step.lemma && p == &step.path)
                && self
                    .lemmas
                    .get(&step.lemma)
                    .and_then(|ls| navigate_at(&ls.root, &step.path))
                    .is_some_and(is_open_obligation);

            if !still_valid {
                results.push(StepOutcome {
                    node: step.node_label,
                    lemma: step.lemma,
                    method: step.method_label,
                    committed: false,
                    note: Some("stale target node; skipped on commit".to_string()),
                    children: Vec::new(),
                });
                continue;
            }

            // Evict any old descendants (e.g. if node had stale children).
            let old_id_children = {
                let ls = self.lemmas.get_mut(&step.lemma).expect("lemma exists");
                let id_node = navigate_id_mut(&mut ls.id_tree, &step.path)
                    .expect("id_tree matches proof tree");
                std::mem::take(&mut id_node.children)
            };
            for old_child in old_id_children.values() {
                self.evict_subtree_ids(old_child);
            }

            // Allocate fresh monotonic IDs for the new children in BTreeMap order.
            let mut new_id_children = BTreeMap::new();
            let mut child_outcomes = Vec::with_capacity(children.len());
            let mut child_path = step.path.clone();
            for (case, child_node) in &children {
                child_path.push(case.clone());
                let child_id = self.alloc_id(&step.lemma, &child_path);
                child_path.pop();
                new_id_children.insert(
                    case.clone(),
                    IdTree {
                        id: child_id,
                        children: BTreeMap::new(),
                    },
                );
                child_outcomes.push(ChildOutcome {
                    id: format_node_id(child_id),
                    case: display_case_name(case),
                    status: format_node_status(child_node.status).to_string(),
                    open: is_open_obligation(child_node),
                });
            }

            // Install into ProofNode and IdTree, then recompute ancestor statuses.
            {
                let ls = self.lemmas.get_mut(&step.lemma).expect("lemma exists");
                let node =
                    navigate_mut(&mut ls.root, &step.path).expect("path checked before commit");
                node.method = step.method;
                node.children = children;
                node.status = status;
                recompute_ancestor_statuses(&mut ls.root, &step.path);

                let id_node = navigate_id_mut(&mut ls.id_tree, &step.path)
                    .expect("id_tree path checked before commit");
                id_node.children = new_id_children;
            }

            let case_names: Vec<String> = child_outcomes.iter().map(|c| c.case.clone()).collect();
            self.record_history(
                "submit",
                &step.lemma,
                step.path,
                format!("{} -> [{}]", step.method_label, case_names.join(", ")),
            );

            results.push(StepOutcome {
                node: step.node_label,
                lemma: step.lemma,
                method: step.method_label,
                committed: true,
                note: None,
                children: child_outcomes,
            });
        }

        let (verdict, decided, open_obligations) = self.lemma_verdict_summary(&last_lemma);
        Ok(SubmitInfo {
            results,
            lemma: last_lemma,
            verdict,
            decided,
            open_obligations,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn submit_auto(
        &mut self,
        nodes: &[String],
        use_frontier: bool,
        raw_patterns: &[String],
        use_regex: bool,
        max_steps: usize,
        max_depth: usize,
        timeout_secs: Option<u64>,
        only_closed: bool,
    ) -> Result<SubmitAutoInfo, String> {
        if raw_patterns.is_empty() {
            return Err(
                "submit-auto requires at least one --pattern/-p matcher (e.g. -p \"St_1_UE(\")"
                    .to_string(),
            );
        }
        let patterns: Vec<CompiledPattern> = raw_patterns
            .iter()
            .map(|p| CompiledPattern::compile(p, use_regex))
            .collect::<Result<_, _>>()?;

        let target_ids = self.resolve_targets(nodes, use_frontier)?;
        let deadline = timeout_secs
            .or(Some(DEFAULT_SUBMIT_AUTO_TIMEOUT_SECS))
            .filter(|&s| s > 0)
            .map(|s| Instant::now() + Duration::from_secs(s));

        struct PreparedTarget {
            id: u64,
            node_label: String,
            lemma: String,
            path: Vec<String>,
            sys: System,
        }

        let mut seen_ids = BTreeSet::new();
        let mut affected_lemmas = BTreeSet::new();
        let mut prepared = Vec::with_capacity(target_ids.len());
        for raw_id in &target_ids {
            let (id, lemma, path) = self.resolve_node_id(raw_id)?;
            if !seen_ids.insert(id) {
                return Err(format!(
                    "duplicate target node {raw_id} in the same submit-auto batch"
                ));
            }
            let state = self
                .lemmas
                .get(&lemma)
                .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
            let node =
                navigate_at(&state.root, &path).ok_or_else(|| format!("stale node {raw_id:?}"))?;
            if !is_open_obligation(node) {
                return Err(format!("node {raw_id} is not an open obligation"));
            }
            let sys = node
                .annotation
                .system()
                .ok_or_else(|| format!("node {raw_id} has no annotated constraint system"))?
                .clone();
            affected_lemmas.insert(lemma.clone());
            prepared.push(PreparedTarget {
                id,
                node_label: format_node_id(id),
                lemma,
                path,
                sys,
            });
        }

        // Pre-warm source caches before parallel Rayon execution.
        for lemma in &affected_lemmas {
            let kind = self.lemma_source_kind(lemma)?;
            self.session
                .context_for_sources(kind)
                .map_err(|e| format!("source precomputation for {lemma:?}: {e}"))?;
        }

        let trace_flags: BTreeMap<String, Arc<AtomicBool>> = affected_lemmas
            .iter()
            .map(|l| (l.clone(), Arc::new(AtomicBool::new(false))))
            .collect();

        struct ComputedTarget {
            target: PreparedTarget,
            subtree: ProofNode,
            steps_applied: usize,
            stop_reason: &'static str,
        }

        let session = &self.session;
        let maude_pool = self.closed.maude_pool.clone();
        let computed: Vec<Result<ComputedTarget, String>> = prepared
            .into_par_iter()
            .map(|target| {
                let base_ctx = session
                    .context_for_lemma(&target.lemma)
                    .map_err(|e| format!("proof context: {e}"))?;
                let lease = maude_pool
                    .as_ref()
                    .and_then(|pool| pool.try_acquire_ready());
                let worker_ctx = match &lease {
                    Some(l) => base_ctx.with_swapped_maude(l.handle().clone()),
                    None => base_ctx,
                };
                let found_trace = trace_flags
                    .get(&target.lemma)
                    .expect("lemma trace flag exists");

                let mut subtree = ProofNode {
                    method: ProofMethod::Sorry(None),
                    annotation: ProofAnnotation::checked(target.sys.clone()),
                    children: BTreeMap::new(),
                    status: NodeStatus::Sorry,
                };
                let mut steps_applied = 0usize;
                let mut limit_hit: Option<&'static str> = None;

                let _active_deadline = DeadlineGuard::install(deadline);
                expand_pattern_node(
                    &mut subtree,
                    &worker_ctx,
                    target.path.len(),
                    0,
                    &patterns,
                    &mut steps_applied,
                    max_steps,
                    max_depth,
                    deadline,
                    found_trace,
                    &mut limit_hit,
                )?;
                drop(_active_deadline);

                drop(worker_ctx);
                drop(lease);

                let stop_reason = if subtree.status == NodeStatus::Solved {
                    "trace_found"
                } else if is_closed_node_status(subtree.status) {
                    "closed"
                } else if let Some(reason) = limit_hit {
                    reason
                } else {
                    "no_match"
                };

                Ok(ComputedTarget {
                    target,
                    subtree,
                    steps_applied,
                    stop_reason,
                })
            })
            .collect();

        // Commit sequentially with optimistic validation.
        let mut results = Vec::with_capacity(computed.len());
        let mut targets_closed = 0usize;
        let mut total_steps_applied = 0usize;
        let mut stopped_reason: Option<String> = None;
        let mut last_lemma = self.active_lemma.clone();

        for item in computed {
            let ct = item?;
            last_lemma = ct.target.lemma.clone();

            if self.is_lemma_decided(&ct.target.lemma) {
                if stopped_reason.is_none() {
                    stopped_reason = Some("lemma decided".to_string());
                }
                results.push(SubmitAutoTargetOutcome {
                    node: ct.target.node_label,
                    lemma: ct.target.lemma,
                    committed: false,
                    status: format_node_status(NodeStatus::Sorry).to_string(),
                    steps_applied: 0,
                    new_open_nodes: Vec::new(),
                    stop_reason: "lemma_decided".to_string(),
                });
                continue;
            }

            if ct.steps_applied == 0 {
                if ct.stop_reason == "timeout" && stopped_reason.is_none() {
                    stopped_reason = Some("timeout exhausted".to_string());
                }
                results.push(SubmitAutoTargetOutcome {
                    node: ct.target.node_label,
                    lemma: ct.target.lemma,
                    committed: false,
                    status: format_node_status(ct.subtree.status).to_string(),
                    steps_applied: 0,
                    new_open_nodes: Vec::new(),
                    stop_reason: ct.stop_reason.to_string(),
                });
                continue;
            }

            let closed = is_closed_node_status(ct.subtree.status);
            if only_closed && !closed {
                results.push(SubmitAutoTargetOutcome {
                    node: ct.target.node_label,
                    lemma: ct.target.lemma,
                    committed: false,
                    status: format_node_status(ct.subtree.status).to_string(),
                    steps_applied: ct.steps_applied,
                    new_open_nodes: Vec::new(),
                    stop_reason: "only_closed_discarded".to_string(),
                });
                continue;
            }

            let still_valid = self
                .id_index
                .get(&ct.target.id)
                .is_some_and(|(l, p)| l == &ct.target.lemma && p == &ct.target.path)
                && self
                    .lemmas
                    .get(&ct.target.lemma)
                    .and_then(|ls| navigate_at(&ls.root, &ct.target.path))
                    .is_some_and(is_open_obligation);

            if !still_valid {
                results.push(SubmitAutoTargetOutcome {
                    node: ct.target.node_label,
                    lemma: ct.target.lemma,
                    committed: false,
                    status: format_node_status(ct.subtree.status).to_string(),
                    steps_applied: 0,
                    new_open_nodes: Vec::new(),
                    stop_reason: "stale".to_string(),
                });
                continue;
            }

            let subtree_status = ct.subtree.status;
            let new_open_nodes =
                self.graft_subtree(&ct.target.lemma, ct.target.id, &ct.target.path, ct.subtree);
            total_steps_applied += ct.steps_applied;
            if closed {
                targets_closed += 1;
            }
            if subtree_status == NodeStatus::Solved && stopped_reason.is_none() {
                stopped_reason = Some("lemma decided".to_string());
            } else if ct.stop_reason == "timeout" && stopped_reason.is_none() {
                stopped_reason = Some("timeout exhausted".to_string());
            }

            self.record_history(
                "submit-auto",
                &ct.target.lemma,
                ct.target.path,
                format!(
                    "{} -> {} (+{} steps, {} open, {})",
                    ct.target.node_label,
                    format_node_status(subtree_status),
                    ct.steps_applied,
                    new_open_nodes.len(),
                    ct.stop_reason
                ),
            );

            results.push(SubmitAutoTargetOutcome {
                node: ct.target.node_label,
                lemma: ct.target.lemma,
                committed: true,
                status: format_node_status(subtree_status).to_string(),
                steps_applied: ct.steps_applied,
                new_open_nodes,
                stop_reason: ct.stop_reason.to_string(),
            });
        }

        let (verdict, decided, open_obligations) = self.lemma_verdict_summary(&last_lemma);
        Ok(SubmitAutoInfo {
            results,
            targets_closed,
            total_steps_applied,
            stopped_reason,
            lemma: last_lemma,
            verdict,
            decided,
            open_obligations,
        })
    }

    fn auto(
        &mut self,
        nodes: &[String],
        use_frontier: bool,
        depth: Option<usize>,
        timeout_secs: Option<u64>,
        node_timeout_secs: Option<u64>,
        keep_partial: bool,
    ) -> Result<AutoInfo, String> {
        let target_ids = self.resolve_targets(nodes, use_frontier)?;
        let effective_total_timeout = match (depth, timeout_secs) {
            (None, None) => Some(DEFAULT_AUTO_TIMEOUT_SECS),
            (_, Some(0)) => None,
            (_, t) => t,
        };
        let total_deadline =
            effective_total_timeout.map(|secs| Instant::now() + Duration::from_secs(secs));
        let proof_bound = depth.unwrap_or(usize::MAX);

        let mut outcomes = Vec::with_capacity(target_ids.len());
        let mut skipped_targets = 0usize;
        let mut stopped_reason: Option<String> = None;
        let mut last_lemma = self.active_lemma.clone();

        // Run sequentially per target node: each call already forks internally
        // via `visit_forked` + `maude_pool`, and sequential execution avoids
        // nested-Rayon oversubscription and `template_ctx.maude` contention.
        for (idx, raw_id) in target_ids.iter().enumerate() {
            let (id, lemma, path) = self.resolve_node_id(raw_id)?;
            last_lemma = lemma.clone();

            if self.is_lemma_decided(&lemma) {
                skipped_targets = target_ids.len() - idx;
                stopped_reason = Some("lemma already decided".to_string());
                break;
            }

            let remaining_targets = (target_ids.len() - idx) as u64;
            let node_budget_ms = match (total_deadline, node_timeout_secs) {
                (Some(dl), node_cap) => {
                    let remaining_ms =
                        dl.saturating_duration_since(Instant::now()).as_millis() as u64;
                    if remaining_ms == 0 {
                        skipped_targets = target_ids.len() - idx;
                        stopped_reason = Some("total timeout exhausted".to_string());
                        break;
                    }
                    match node_cap {
                        Some(secs) => secs.saturating_mul(1_000).min(remaining_ms),
                        None if remaining_targets == 1 => remaining_ms,
                        None => (remaining_ms / remaining_targets)
                            .max(200)
                            .min(remaining_ms),
                    }
                    .into()
                }
                (None, Some(secs)) => Some(secs.saturating_mul(1_000)),
                (None, None) => None,
            };

            let (sys, old_steps) = {
                let state = self
                    .lemmas
                    .get(&lemma)
                    .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
                let node = navigate_at(&state.root, &path)
                    .ok_or_else(|| format!("stale node {raw_id:?}"))?;
                if !is_open_obligation(node) {
                    return Err(format!("node {raw_id} is not an open obligation"));
                }
                let sys = node
                    .annotation
                    .system()
                    .ok_or_else(|| format!("node {raw_id} has no annotated constraint system"))?
                    .clone();
                (sys, count_proof_steps(node))
            };

            let options = SearchOptions {
                proof_bound,
                ranking_depth_offset: path.len(),
                cut: self.closed.cut,
                oracle_only: self.oracle_only,
            };

            // Install thread-local deadline inside this execution scope.
            let _deadline = node_budget_ms.map(ProofDeadlineGuard::set_ms);
            let subtree = prove_system_in_session_with_options(&self.session, &lemma, sys, options)
                .map_err(|e| format!("auto prove failed on {raw_id}: {e}"))?;
            drop(_deadline);

            let new_steps = count_proof_steps(&subtree);
            let steps_added = new_steps.saturating_sub(old_steps);
            let subtree_status = subtree.status;
            let closed = is_closed_node_status(subtree_status);
            let should_commit = closed || depth.is_some() || keep_partial;

            if !should_commit {
                drop(subtree);
                collect_heap();
                outcomes.push(AutoTargetOutcome {
                    node: format_node_id(id),
                    lemma,
                    committed: false,
                    status: format_node_status(subtree_status).to_string(),
                    new_open_nodes: Vec::new(),
                    steps_added,
                    note: Some(
                        "incomplete; discarded (pass --keep-partial or --depth to retain)"
                            .to_string(),
                    ),
                });
                continue;
            }

            let new_open_nodes = self.graft_subtree(&lemma, id, &path, subtree);

            self.record_history(
                "auto",
                &lemma,
                path,
                format!(
                    "{raw_id} -> {} (+{} steps, {} open)",
                    format_node_status(subtree_status),
                    steps_added,
                    new_open_nodes.len()
                ),
            );

            let decided_now = self.is_lemma_decided(&lemma);
            outcomes.push(AutoTargetOutcome {
                node: format_node_id(id),
                lemma,
                committed: true,
                status: format_node_status(subtree_status).to_string(),
                new_open_nodes,
                steps_added,
                note: None,
            });

            if decided_now && idx + 1 < target_ids.len() {
                skipped_targets = target_ids.len() - idx - 1;
                stopped_reason = Some("lemma decided".to_string());
                break;
            }
        }

        let (verdict, decided, open_obligations) = self.lemma_verdict_summary(&last_lemma);
        Ok(AutoInfo {
            results: outcomes,
            skipped_targets,
            stopped_reason,
            lemma: last_lemma,
            verdict,
            decided,
            open_obligations,
        })
    }

    fn graft_subtree(
        &mut self,
        lemma: &str,
        id: u64,
        path: &[String],
        subtree: ProofNode,
    ) -> Vec<String> {
        let old_id_children = {
            let ls = self.lemmas.get_mut(lemma).expect("lemma exists");
            let id_node =
                navigate_id_mut(&mut ls.id_tree, path).expect("id_tree matches proof tree");
            std::mem::take(&mut id_node.children)
        };
        for old_child in old_id_children.values() {
            self.evict_subtree_ids(old_child);
        }

        let mut new_id_children = BTreeMap::new();
        let mut walk_path = path.to_vec();
        for (case, child) in &subtree.children {
            if !child.annotation.is_checked() {
                continue;
            }
            walk_path.push(case.clone());
            let child_tree = self.assign_fresh_ids(lemma, child, &mut walk_path);
            walk_path.pop();
            new_id_children.insert(case.clone(), child_tree);
        }

        let new_id_root = IdTree {
            id,
            children: new_id_children,
        };
        let mut sub_frontier = Vec::new();
        let mut sub_path = path.to_vec();
        collect_frontier(
            &subtree,
            &new_id_root,
            false,
            &mut sub_path,
            &mut sub_frontier,
        );
        let new_open_nodes: Vec<String> = sub_frontier.into_iter().map(|r| r.id).collect();

        {
            let ls = self.lemmas.get_mut(lemma).expect("lemma exists");
            let node = navigate_mut(&mut ls.root, path).expect("path checked");
            *node = subtree;
            recompute_ancestor_statuses(&mut ls.root, path);

            let id_node = navigate_id_mut(&mut ls.id_tree, path).expect("id_tree path");
            *id_node = new_id_root;
        }
        new_open_nodes
    }

    fn is_lemma_decided(&self, lemma: &str) -> bool {
        self.lemmas
            .get(lemma)
            .is_some_and(|ls| is_decided(proof_status(&ls.root)))
    }

    fn reset(&mut self, raw_id: &str) -> Result<ResetInfo, String> {
        let (id, lemma, path) = self.resolve_node_id(raw_id)?;
        let evicted = {
            let ls = self
                .lemmas
                .get_mut(&lemma)
                .ok_or_else(|| format!("lemma {lemma:?} is not loaded"))?;
            let node = navigate_mut(&mut ls.root, &path)
                .ok_or_else(|| format!("stale node {raw_id:?}"))?;
            if !node.annotation.is_checked() {
                return Err(format!("node {raw_id} has no checked constraint system"));
            }
            node.method = ProofMethod::Sorry(Some("removed".into()));
            node.children.clear();
            node.status = NodeStatus::Sorry;
            recompute_ancestor_statuses(&mut ls.root, &path);

            let id_node = navigate_id_mut(&mut ls.id_tree, &path)
                .ok_or_else(|| format!("stale node {raw_id:?}"))?;
            std::mem::take(&mut id_node.children)
        };

        let mut evicted_descendants = 0;
        for child in evicted.values() {
            evicted_descendants += self.evict_subtree_ids(child);
        }
        collect_heap();

        self.record_history(
            "reset",
            &lemma,
            path,
            format!(
                "{} (evicted {} descendants)",
                format_node_id(id),
                evicted_descendants
            ),
        );

        let (verdict, _, open_obligations) = self.lemma_verdict_summary(&lemma);
        Ok(ResetInfo {
            node: format_node_id(id),
            lemma,
            evicted_descendants,
            verdict,
            open_obligations,
        })
    }

    fn checkpoint(&mut self, name: &str) -> Result<CheckpointInfo, String> {
        if name.trim().is_empty() {
            return Err("checkpoint name cannot be empty".to_string());
        }
        let lemma = self.active_lemma.clone();
        {
            let ls = self
                .lemmas
                .get_mut(&lemma)
                .expect("active lemma is always loaded");
            ls.checkpoints
                .insert(name.to_string(), (ls.root.clone(), ls.id_tree.clone()));
        }
        self.record_history("checkpoint", &lemma, Vec::new(), name.to_string());
        let (verdict, _, open_obligations) = self.lemma_verdict_summary(&lemma);
        Ok(CheckpointInfo {
            action: "saved".to_string(),
            name: name.to_string(),
            lemma,
            verdict,
            open_obligations,
        })
    }

    fn rollback(&mut self, name: &str) -> Result<CheckpointInfo, String> {
        let lemma = self.active_lemma.clone();
        {
            let ls = self
                .lemmas
                .get_mut(&lemma)
                .expect("active lemma is always loaded");
            let Some((saved_root, saved_ids)) = ls.checkpoints.get(name).cloned() else {
                let avail: Vec<&str> = ls.checkpoints.keys().map(String::as_str).collect();
                return Err(format!(
                    "unknown checkpoint {name:?} for lemma {lemma:?}; available: {}",
                    if avail.is_empty() {
                        "(none)".to_string()
                    } else {
                        avail.join(", ")
                    }
                ));
            };
            ls.root = saved_root;
            ls.id_tree = saved_ids;
        }
        // Rebuild the flat ID index for this lemma without rewinding `next_id`,
        // so any post-rollback nodes get brand-new IDs that never collide with
        // dead-end IDs from the discarded branch.
        self.rebuild_lemma_id_index(&lemma);
        collect_heap();
        self.record_history("rollback", &lemma, Vec::new(), name.to_string());
        let (verdict, _, open_obligations) = self.lemma_verdict_summary(&lemma);
        Ok(CheckpointInfo {
            action: "restored".to_string(),
            name: name.to_string(),
            lemma,
            verdict,
            open_obligations,
        })
    }

    fn export(&mut self) -> Result<String, String> {
        // Materialize every untouched lemma that already had a stored proof in
        // the input `.spthy`, so `pretty_closed_theory` never clobbers it to
        // `by sorry`.
        let to_load: Vec<String> = self
            .closed
            .theory
            .lemmas()
            .filter(|l| l.proof.is_some() && !self.lemmas.contains_key(&l.name))
            .map(|l| l.name.clone())
            .collect();
        for name in to_load {
            self.ensure_lemma_loaded(&name)?;
        }

        let proved_lemmas: Vec<ProvedLemma> = self
            .closed
            .theory
            .lemmas()
            .filter_map(|l| {
                self.lemmas.get(&l.name).map(|ls| ProvedLemma {
                    name: l.name.clone(),
                    proof_body: Some(pretty_proof_body(&ls.root)),
                })
            })
            .collect();
        let wf_block = format_wf_block(&self.closed.wf_report);
        Ok(pretty_closed_theory(
            &self.closed.theory,
            &proved_lemmas,
            &wf_block,
            &self.build_info,
        ))
    }

    fn resolve_targets(&self, nodes: &[String], use_frontier: bool) -> Result<Vec<String>, String> {
        if use_frontier {
            let info = self.frontier(false, None, false, None)?;
            let ids: Vec<String> = info.rows.into_iter().map(|r| r.id).collect();
            if ids.is_empty() {
                return Err(format!(
                    "no open frontier obligations for lemma {:?} (verdict: {})",
                    info.lemma, info.verdict
                ));
            }
            return Ok(ids);
        }
        if nodes.is_empty() {
            return Err("specify one or more node IDs (e.g. n0) or pass --frontier".to_string());
        }
        Ok(nodes.to_vec())
    }

    fn lemma_verdict_summary(&self, lemma: &str) -> (String, bool, usize) {
        let exists_trace = self.lemma_exists_trace(lemma);
        let state = self.lemmas.get(lemma).expect("lemma is loaded");
        let st = proof_status(&state.root);
        let decided = is_decided(st);
        let (open_ob, _, _) = count_leaf_buckets(&state.root, decided);
        (
            show_proof_status(exists_trace, st).to_string(),
            decided,
            open_ob,
        )
    }

    fn record_history(&mut self, op: &str, lemma: &str, path: Vec<String>, detail: String) {
        let seq = self.history.len() + 1;
        self.history.push(HistoryEntry {
            seq,
            op: op.to_string(),
            lemma: lemma.to_string(),
            path,
            detail,
        });
    }
}

fn collect_heap() {
    #[cfg(not(target_os = "windows"))]
    unsafe {
        rustfs_mimalloc_sys::mi_heap_collect(rustfs_mimalloc_sys::mi_heap_main(), true);
    }
}

pub(crate) fn format_node_id(id: u64) -> String {
    format!("n{id}")
}

pub(crate) fn parse_node_id(raw: &str) -> Result<u64, String> {
    let digits = raw.strip_prefix('n').unwrap_or(raw);
    digits
        .parse::<u64>()
        .map_err(|_| format!("invalid node id {raw:?} (expected e.g. n0)"))
}

fn quantifier_label(exists_trace: bool) -> &'static str {
    if exists_trace {
        "exists-trace"
    } else {
        "all-traces"
    }
}

fn is_decided(st: ProofStatus) -> bool {
    matches!(st, ProofStatus::TraceFound | ProofStatus::Complete)
}

fn is_closed_node_status(st: NodeStatus) -> bool {
    matches!(
        st,
        NodeStatus::Contradictory | NodeStatus::Solved | NodeStatus::Unfinishable
    )
}

struct CompiledPattern {
    raw: String,
    regex: Option<fancy_regex::Regex>,
}

impl CompiledPattern {
    fn compile(raw: &str, use_regex: bool) -> Result<Self, String> {
        let regex = if use_regex {
            Some(
                fancy_regex::Regex::new(raw)
                    .map_err(|e| format!("invalid regex pattern {raw:?}: {e}"))?,
            )
        } else {
            None
        };
        Ok(Self {
            raw: raw.to_string(),
            regex,
        })
    }

    fn matches(&self, text: &str) -> bool {
        match &self.regex {
            Some(re) => re.is_match(text).unwrap_or(false),
            None => text.contains(&self.raw),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_pattern_node(
    node: &mut ProofNode,
    ctx: &ProofContext,
    abs_depth: usize,
    rel_depth: usize,
    patterns: &[CompiledPattern],
    steps_applied: &mut usize,
    max_steps: usize,
    max_depth: usize,
    deadline: Option<Instant>,
    found_trace: &AtomicBool,
    limit_hit: &mut Option<&'static str>,
) -> Result<(), String> {
    if found_trace.load(Ordering::Relaxed) {
        if limit_hit.is_none() {
            *limit_hit = Some("trace_found");
        }
        return Ok(());
    }
    if !is_open_obligation(node) {
        return Ok(());
    }
    if *steps_applied >= max_steps {
        if limit_hit.is_none() {
            *limit_hit = Some("max_steps");
        }
        return Ok(());
    }
    if rel_depth >= max_depth {
        if limit_hit.is_none() {
            *limit_hit = Some("max_depth");
        }
        return Ok(());
    }
    if deadline.is_some_and(|d| Instant::now() >= d) {
        if limit_hit.is_none() {
            *limit_hit = Some("timeout");
        }
        return Ok(());
    }

    let Some(sys) = node.annotation.system() else {
        return Ok(());
    };
    let ranked = ranked_applicable_methods(ctx, sys, abs_depth)?;
    let labeled: Vec<(ProofMethod, String)> = ranked
        .into_iter()
        .filter(|(m, _)| !matches!(m, ProofMethod::Sorry(_)))
        .map(|(m, _)| {
            let label = pretty_proof_method_doc(&m).render();
            (m, label)
        })
        .collect();

    let chosen = patterns.iter().find_map(|pat| {
        labeled
            .iter()
            .find(|(_, label)| pat.matches(label))
            .map(|(m, _)| m.clone())
    });

    let Some(method) = chosen else {
        return Ok(());
    };

    let Some(cases) = exec_proof_method(ctx, &method, sys)
        .map_err(|e| format!("exec method in submit-auto: {e}"))?
    else {
        if deadline_reached() && limit_hit.is_none() {
            *limit_hit = Some("timeout");
        }
        return Ok(());
    };
    let Some((status, children)) = build_children(ctx, &method, cases)? else {
        if limit_hit.is_none() {
            *limit_hit = Some("timeout");
        }
        return Ok(());
    };
    node.method = method;
    node.children = children;
    node.status = status;
    *steps_applied += 1;

    if node.status == NodeStatus::Solved {
        found_trace.store(true, Ordering::Relaxed);
        return Ok(());
    }

    for child in node.children.values_mut() {
        if is_open_obligation(child) {
            expand_pattern_node(
                child,
                ctx,
                abs_depth + 1,
                rel_depth + 1,
                patterns,
                steps_applied,
                max_steps,
                max_depth,
                deadline,
                found_trace,
                limit_hit,
            )?;
            if found_trace.load(Ordering::Relaxed) {
                break;
            }
        }
    }
    if !node.children.is_empty() {
        node.status = rollup_status(&node.children);
    }
    Ok(())
}

fn is_open_obligation(node: &ProofNode) -> bool {
    matches!(node.method, ProofMethod::Sorry(_)) && node.annotation.is_checked()
}

fn open_kind_and_reason(node: &ProofNode) -> Option<(&'static str, Option<String>)> {
    if !node.annotation.is_checked() {
        return None;
    }
    let ProofMethod::Sorry(reason) = &node.method else {
        return None;
    };
    let kind = match reason.as_deref() {
        Some(INVALID_STEP_REASON) => "invalid_step",
        Some(UNHANDLED_CASE_REASON) => "unhandled_case",
        _ => "sorry",
    };
    Some((kind, reason.clone()))
}

fn format_node_status(s: NodeStatus) -> &'static str {
    match s {
        NodeStatus::Open => "open",
        NodeStatus::Solved => "solved",
        NodeStatus::Contradictory => "contradictory",
        NodeStatus::Unfinishable => "unfinishable",
        NodeStatus::Sorry => "sorry",
    }
}

fn display_case_name(case: &str) -> String {
    if case.is_empty() {
        "(single-case)".to_string()
    } else {
        case.to_string()
    }
}

fn display_branch(path: &[String]) -> String {
    if path.is_empty() {
        "(root)".to_string()
    } else {
        path.iter()
            .map(|c| display_case_name(c))
            .collect::<Vec<_>>()
            .join("/")
    }
}

fn count_proof_steps(node: &ProofNode) -> usize {
    1 + node.children.values().map(count_proof_steps).sum::<usize>()
}

fn count_leaf_buckets(node: &ProofNode, decided: bool) -> (usize, usize, usize) {
    if !node.annotation.is_checked() {
        return (0, 0, 0);
    }
    let mut open_obligations = 0;
    let mut raw_open = 0;
    let mut unfinishable = 0;

    if let Some((kind, _)) = open_kind_and_reason(node) {
        raw_open += 1;
        if !(decided && kind == "sorry") {
            open_obligations += 1;
        }
    } else if matches!(
        node.method,
        ProofMethod::Finished(
            tamarin_theory::constraint::solver::proof_method::Result::Unfinishable
        )
    ) {
        unfinishable += 1;
    }

    for child in node.children.values() {
        let (co, cr, cu) = count_leaf_buckets(child, decided);
        open_obligations += co;
        raw_open += cr;
        unfinishable += cu;
    }
    (open_obligations, raw_open, unfinishable)
}

fn collect_id_index(tree: &IdTree, path: &mut Vec<String>, out: &mut Vec<(u64, Vec<String>)>) {
    out.push((tree.id, path.clone()));
    for (case, child) in &tree.children {
        path.push(case.clone());
        collect_id_index(child, path, out);
        path.pop();
    }
}

fn collect_frontier(
    node: &ProofNode,
    id_tree: &IdTree,
    suppress_decided_sorry: bool,
    path: &mut Vec<String>,
    out: &mut Vec<FrontierRow>,
) {
    if !node.annotation.is_checked() {
        return;
    }
    if let Some((kind, reason)) = open_kind_and_reason(node)
        && !(suppress_decided_sorry && kind == "sorry")
    {
        let open_goals = node
            .annotation
            .system()
            .map(|sys| sys.goals.iter().filter(|(_, st)| !st.solved).count())
            .unwrap_or(0);
        out.push(FrontierRow {
            id: format_node_id(id_tree.id),
            depth: path.len(),
            branch: display_branch(path),
            path: path.clone(),
            kind: kind.to_string(),
            reason,
            open_goals,
        });
    }
    for (case, child) in &node.children {
        if !child.annotation.is_checked() {
            continue;
        }
        if let Some(child_id_tree) = id_tree.children.get(case) {
            path.push(case.clone());
            collect_frontier(child, child_id_tree, suppress_decided_sorry, path, out);
            path.pop();
        }
    }
}

fn collect_nodes(
    node: &ProofNode,
    id_tree: &IdTree,
    parent: Option<String>,
    path: &mut Vec<String>,
    out: &mut Vec<NodeRow>,
) -> usize {
    if !node.annotation.is_checked() {
        return 0;
    }
    let idx = out.len();
    let id_str = format_node_id(id_tree.id);
    let checked_children: Vec<(&String, &ProofNode, &IdTree)> = node
        .children
        .iter()
        .filter_map(|(c, ch)| {
            ch.annotation
                .is_checked()
                .then(|| id_tree.children.get(c).map(|id_ch| (c, ch, id_ch)))
                .flatten()
        })
        .collect();

    let kind = if is_open_obligation(node) {
        "open"
    } else if checked_children.is_empty() {
        "closed"
    } else {
        "internal"
    };

    out.push(NodeRow {
        id: id_str.clone(),
        parent,
        depth: path.len(),
        branch: display_branch(path),
        path: path.clone(),
        kind: kind.to_string(),
        status: format_node_status(node.status).to_string(),
        applied: pretty_proof_method_doc(&node.method).render(),
        n_open_below: 0,
    });

    let mut open_below = usize::from(is_open_obligation(node));
    for (case, child, child_id_tree) in checked_children {
        path.push(case.clone());
        open_below += collect_nodes(child, child_id_tree, Some(id_str.clone()), path, out);
        path.pop();
    }
    out[idx].n_open_below = open_below;
    open_below
}

fn navigate_at<'a>(mut node: &'a ProofNode, path: &[String]) -> Option<&'a ProofNode> {
    for seg in path {
        node = node.children.get(seg)?;
    }
    Some(node)
}

fn navigate_mut<'a>(mut node: &'a mut ProofNode, path: &[String]) -> Option<&'a mut ProofNode> {
    for seg in path {
        node = node.children.get_mut(seg)?;
    }
    Some(node)
}

fn navigate_id_mut<'a>(mut node: &'a mut IdTree, path: &[String]) -> Option<&'a mut IdTree> {
    for seg in path {
        node = node.children.get_mut(seg)?;
    }
    Some(node)
}

fn recompute_ancestor_statuses(root: &mut ProofNode, path: &[String]) {
    for len in (0..path.len()).rev() {
        if let Some(anc) = navigate_mut(root, &path[..len]) {
            anc.status = rollup_status(&anc.children);
        }
    }
}

fn empty_case_status(method: &ProofMethod) -> NodeStatus {
    match method {
        ProofMethod::Sorry(_) | ProofMethod::Invalidated => NodeStatus::Sorry,
        ProofMethod::Finished(r) => node_status_of(r),
        ProofMethod::Simplify | ProofMethod::SolveGoal(_) | ProofMethod::Induction => {
            NodeStatus::Contradictory
        }
    }
}

fn build_children(
    ctx: &ProofContext,
    method: &ProofMethod,
    cases: Vec<(String, System)>,
) -> Result<Option<(NodeStatus, BTreeMap<String, ProofNode>)>, String> {
    if cases.is_empty() {
        return Ok(Some((empty_case_status(method), BTreeMap::new())));
    }
    let mut children = BTreeMap::new();
    for (name, sys) in cases {
        if deadline_reached() {
            return Ok(None);
        }
        let (status, leaf_method) =
            match is_finished(ctx, &sys).map_err(|e| format!("is_finished failed: {e}"))? {
                Some(r) => (node_status_of(&r), ProofMethod::Finished(r)),
                None => (NodeStatus::Sorry, ProofMethod::Sorry(None)),
            };
        children.insert(
            name,
            ProofNode {
                method: leaf_method,
                annotation: ProofAnnotation::checked(sys),
                children: BTreeMap::new(),
                status,
            },
        );
    }
    Ok(Some((rollup_status(&children), children)))
}

fn ranked_applicable_methods(
    ctx: &ProofContext,
    sys: &System,
    depth: usize,
) -> Result<Vec<(ProofMethod, String)>, String> {
    let candidates = candidate_methods_with_expl(sys, ctx, depth)
        .map_err(|e| format!("ranking proof methods: {e}"))?;
    let mut out = Vec::new();
    for (m, expl) in candidates {
        if is_applicable_for_display(ctx, &m, sys)
            .map_err(|e| format!("checking method applicability: {e}"))?
        {
            out.push((m, expl));
        }
    }
    Ok(out)
}

fn formulas_of(sys: &System) -> Vec<String> {
    let mut sorted: Vec<&tamarin_theory::guarded::Guarded> =
        sys.formulas.iter().map(|f| f.as_ref()).collect();
    sorted.sort();
    sorted.dedup();
    sorted.into_iter().map(pretty_guarded_rendered).collect()
}

fn open_goals_of(sys: &System) -> Vec<String> {
    let mut open: Vec<_> = sys.goals.iter().filter(|(_, st)| !st.solved).collect();
    open.sort_by(|a, b| a.0.cmp(&b.0));
    open.iter().map(|(g, _)| pretty_goal(g)).collect()
}
