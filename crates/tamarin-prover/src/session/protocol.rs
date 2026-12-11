// Currently GPL 3.0; see README.md for licensing details.

//! Wire protocol (JSON lines over a Unix-domain socket) between the short-lived
//! `tamarin-rs session <cmd>` client and the long-lived session daemon.

use serde::{Deserialize, Serialize};

/// One client RPC request sent as a single JSON line.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub(crate) enum Request {
    Status,
    SwitchLemma {
        lemma: String,
    },
    Frontier {
        all: bool,
        pattern: Option<String>,
        regex: bool,
        limit: Option<usize>,
    },
    Nodes,
    Show {
        node: String,
    },
    Methods {
        nodes: Vec<String>,
        frontier: bool,
        pattern: Option<String>,
        regex: bool,
        first: bool,
        limit: Option<usize>,
    },
    Submit {
        steps: Vec<SubmitPair>,
    },
    SubmitAuto {
        nodes: Vec<String>,
        frontier: bool,
        patterns: Vec<String>,
        regex: bool,
        max_steps: usize,
        max_depth: usize,
        timeout_secs: Option<u64>,
        only_closed: bool,
    },
    Auto {
        nodes: Vec<String>,
        frontier: bool,
        depth: Option<usize>,
        timeout_secs: Option<u64>,
        node_timeout_secs: Option<u64>,
        keep_partial: bool,
    },
    Reset {
        node: String,
    },
    Checkpoint {
        name: String,
    },
    Rollback {
        name: String,
    },
    Export,
    History,
    Stop,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SubmitPair {
    pub node: String,
    pub index: usize,
}

/// Top-level RPC response envelope.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub(crate) enum Response {
    Ok { payload: ResponsePayload },
    Err { message: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(crate) enum ResponsePayload {
    Status(StatusInfo),
    Frontier(FrontierInfo),
    Nodes(NodesInfo),
    Show(ShowInfo),
    Methods(MethodsInfo),
    Submit(SubmitInfo),
    SubmitAuto(SubmitAutoInfo),
    Auto(AutoInfo),
    Reset(ResetInfo),
    Checkpoint(CheckpointInfo),
    Export { theory_text: String },
    History { entries: Vec<HistoryEntry> },
    Stopped,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct StatusInfo {
    pub theory: String,
    pub input_file: String,
    pub active_lemma: String,
    pub quantifier: String,
    pub verdict: String,
    pub decided: bool,
    pub open_obligations: usize,
    pub raw_open_leaves: usize,
    pub unfinishable_leaves: usize,
    pub proof_steps: usize,
    pub checkpoints: Vec<String>,
    pub history_len: usize,
    pub lemmas: Vec<LemmaOverview>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct LemmaOverview {
    pub name: String,
    pub quantifier: String,
    pub loaded: bool,
    pub verdict: String,
    pub open_obligations: usize,
    pub proof_steps: usize,
    pub active: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct FrontierInfo {
    pub lemma: String,
    pub quantifier: String,
    pub verdict: String,
    pub decided: bool,
    pub unfinishable_leaves: usize,
    pub total_rows: usize,
    pub rows: Vec<FrontierRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct FrontierRow {
    pub id: String,
    pub depth: usize,
    pub branch: String,
    pub path: Vec<String>,
    pub kind: String,
    pub reason: Option<String>,
    pub open_goals: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct NodesInfo {
    pub lemma: String,
    pub verdict: String,
    pub rows: Vec<NodeRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct NodeRow {
    pub id: String,
    pub parent: Option<String>,
    pub depth: usize,
    pub branch: String,
    pub path: Vec<String>,
    pub kind: String,
    pub status: String,
    pub applied: String,
    pub n_open_below: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct MethodRow {
    pub node: String,
    pub idx: usize,
    pub method: String,
    pub explanation: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct MethodsInfo {
    pub lemma: String,
    pub total_rows: usize,
    pub rows: Vec<MethodRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct ShowInfo {
    pub id: String,
    pub lemma: String,
    pub depth: usize,
    pub branch: String,
    pub path: Vec<String>,
    pub status: String,
    pub applied: String,
    pub open: bool,
    pub formulas: Vec<String>,
    pub open_goals: Vec<String>,
    pub applicable_methods: Vec<MethodRow>,
    pub constraint_system: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct ChildOutcome {
    pub id: String,
    pub case: String,
    pub status: String,
    pub open: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct StepOutcome {
    pub node: String,
    pub lemma: String,
    pub method: String,
    pub committed: bool,
    pub note: Option<String>,
    pub children: Vec<ChildOutcome>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SubmitInfo {
    pub results: Vec<StepOutcome>,
    pub lemma: String,
    pub verdict: String,
    pub decided: bool,
    pub open_obligations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SubmitAutoTargetOutcome {
    pub node: String,
    pub lemma: String,
    pub committed: bool,
    pub status: String,
    pub steps_applied: usize,
    pub new_open_nodes: Vec<String>,
    pub stop_reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SubmitAutoInfo {
    pub results: Vec<SubmitAutoTargetOutcome>,
    pub targets_closed: usize,
    pub total_steps_applied: usize,
    pub stopped_reason: Option<String>,
    pub lemma: String,
    pub verdict: String,
    pub decided: bool,
    pub open_obligations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct AutoTargetOutcome {
    pub node: String,
    pub lemma: String,
    pub committed: bool,
    pub status: String,
    pub new_open_nodes: Vec<String>,
    pub steps_added: usize,
    pub note: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct AutoInfo {
    pub results: Vec<AutoTargetOutcome>,
    pub skipped_targets: usize,
    pub stopped_reason: Option<String>,
    pub lemma: String,
    pub verdict: String,
    pub decided: bool,
    pub open_obligations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct ResetInfo {
    pub node: String,
    pub lemma: String,
    pub evicted_descendants: usize,
    pub verdict: String,
    pub open_obligations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct CheckpointInfo {
    pub action: String,
    pub name: String,
    pub lemma: String,
    pub verdict: String,
    pub open_obligations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct HistoryEntry {
    pub seq: usize,
    pub op: String,
    pub lemma: String,
    pub path: Vec<String>,
    pub detail: String,
}
