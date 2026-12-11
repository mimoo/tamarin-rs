// Currently GPL 3.0; see README.md for licensing details.

//! `tamarin-rs session` — Canopy-style stateful interactive proof-tree CLI.
//!
//! Keeps one closed theory and [`ProverSession`] alive in a detached Unix-socket
//! daemon so coding agents can inspect open proof states, step individual or
//! batched leaves in parallel, graft bounded autoprove subtrees, checkpoint and
//! roll back, and export a complete `.spthy` proof for independent replay under
//! `tamarin-prover`.

#![allow(clippy::disallowed_macros)] // Sanctioned CLI output path for the `session` subcommand.

mod daemon;
mod engine;
mod protocol;

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use clap::{Args as ClapArgs, Subcommand as ClapSubcommand};

use crate::cli::Args;
use crate::run::{
    build_info_for_maude, cli_heuristic_from_opts, default_maude_path, ensure_maude_for_args,
    mk_theory_load_options, write_file_with_dirs, RunError,
};
use crate::session::daemon::{send_request, serve, DEFAULT_IDLE_TIMEOUT_SECS};
use crate::session::engine::SessionEngine;
use crate::session::protocol::{
    AutoInfo, CheckpointInfo, FrontierInfo, HistoryEntry, MethodsInfo, NodesInfo, Request,
    ResetInfo, Response, ResponsePayload, ShowInfo, StatusInfo, SubmitInfo, SubmitPair,
};

/// Default short Unix-domain socket path (well under Linux's 108-byte `sun_path` limit).
pub const DEFAULT_SOCKET_PATH: &str = "/tmp/tamarin-session.sock";

/// Cap default parallelism for session daemons so Docker containers where
/// `nproc` returns host cores do not spawn dozens of Maude helpers.
const DEFAULT_SESSION_MAX_WORKERS: usize = 4;

/// Top-level arguments for `tamarin-rs session <CMD>`.
#[derive(Debug, Clone, ClapArgs)]
pub struct SessionArgs {
    /// Unix-domain socket path for the session daemon (or env `TAMARIN_SESSION_SOCKET`)
    #[arg(long, global = true, value_name = "PATH")]
    pub socket: Option<String>,

    /// Emit machine-readable JSON instead of compact tables
    #[arg(long, global = true)]
    pub json: bool,

    #[command(subcommand)]
    pub cmd: SessionCmd,
}

#[derive(Debug, Clone, ClapSubcommand)]
pub enum SessionCmd {
    /// Load a theory into a background proof session daemon
    Start {
        /// `.spthy` theory file to load
        #[arg(value_name = "FILE")]
        file: String,

        /// Exit the daemon after SECS of inactivity (0 disables; default 1800)
        #[arg(long = "idle-timeout", value_name = "SECS")]
        idle_timeout: Option<u64>,
    },

    /// Internal: run the foreground session daemon (spawned by `session start`)
    #[command(hide = true)]
    Serve {
        #[arg(value_name = "FILE")]
        file: String,

        #[arg(long = "idle-timeout", value_name = "SECS")]
        idle_timeout: Option<u64>,
    },

    /// Show session summary, active lemma verdict, checkpoints, and all lemmas
    Status,

    /// Switch the active lemma (replaying any stored proof lazily)
    Lemma {
        #[arg(value_name = "NAME")]
        name: String,
    },

    /// List open proof obligations for the active lemma
    Frontier {
        /// Include plain `sorry` siblings even when the lemma is already decided
        #[arg(long)]
        all: bool,
    },

    /// List every checked node in the active lemma's proof tree
    Nodes,

    /// Inspect one node's formulas, open goals, applicable methods, and constraint system
    Show {
        #[arg(value_name = "NODE")]
        node: String,
    },

    /// List ranked applicable proof methods for specific nodes or the open frontier
    Methods {
        /// Target node IDs (e.g. n0 n2)
        #[arg(value_name = "NODES")]
        nodes: Vec<String>,

        /// Query every open obligation in the active lemma's frontier
        #[arg(long)]
        frontier: bool,

        /// Keep only methods whose rendered label matches REGEX
        #[arg(long = "match", value_name = "REGEX")]
        pattern: Option<String>,
    },

    /// Apply one or more proof steps (`<node>:<idx>`) in parallel and commit sequentially
    Submit {
        /// Step pairs formatted as `n0:0`
        #[arg(value_name = "NODE:IDX")]
        steps: Vec<String>,

        /// Read `<node> <idx>` or `<node>:<idx>` pairs from stdin (one per line)
        #[arg(long)]
        stdin: bool,
    },

    /// Run Tamarin's autoprover on open leaf nodes and graft the resulting subtrees
    Auto {
        /// Target open node IDs (e.g. n0 n2)
        #[arg(value_name = "NODES")]
        nodes: Vec<String>,

        /// Run on every open obligation in the active lemma's frontier
        #[arg(long)]
        frontier: bool,

        /// Maximum proof depth per target node
        #[arg(long, value_name = "N")]
        depth: Option<usize>,

        /// Per-node search budget in seconds (defaults to 30 when --depth is absent)
        #[arg(long, value_name = "SECS")]
        timeout: Option<u64>,
    },

    /// Reset a node back to an open `sorry` leaf, pruning its descendants
    Reset {
        #[arg(value_name = "NODE")]
        node: String,
    },

    /// Save a named checkpoint of the active lemma's proof tree
    Checkpoint {
        #[arg(value_name = "NAME")]
        name: String,
    },

    /// Restore the active lemma's proof tree to a saved checkpoint
    Rollback {
        #[arg(value_name = "NAME")]
        name: String,
    },

    /// Export the closed theory with all current proofs (for replay under `tamarin-prover`)
    Export {
        /// Write the theory to FILE instead of stdout
        #[arg(short = 'o', long = "out", value_name = "FILE")]
        out: Option<String>,
    },

    /// Show the committed proof-mutation history for this session
    History,

    /// Stop the running session daemon and remove its socket
    Stop,
}

fn socket_path(sargs: &SessionArgs) -> PathBuf {
    if let Some(p) = &sargs.socket {
        return PathBuf::from(p);
    }
    if let Ok(p) = std::env::var("TAMARIN_SESSION_SOCKET")
        && !p.is_empty()
    {
        return PathBuf::from(p);
    }
    PathBuf::from(DEFAULT_SOCKET_PATH)
}

fn daemon_log_path(sock: &Path) -> PathBuf {
    let mut s = sock.as_os_str().to_os_string();
    s.push(".log");
    PathBuf::from(s)
}

/// Entry point called from [`crate::run::run`] for `Subcommand::Session`.
pub(crate) fn run_session(args: &Args, sargs: &SessionArgs) -> Result<i32, RunError> {
    let sock = socket_path(sargs);
    match &sargs.cmd {
        SessionCmd::Start { file, idle_timeout } => {
            start_daemon(args, sargs, &sock, file, *idle_timeout)
        }
        SessionCmd::Serve { file, idle_timeout } => run_serve(args, &sock, file, *idle_timeout),
        SessionCmd::Status => dispatch(&sock, &Request::Status, sargs.json, None),
        SessionCmd::Lemma { name } => dispatch(
            &sock,
            &Request::SwitchLemma {
                lemma: name.clone(),
            },
            sargs.json,
            None,
        ),
        SessionCmd::Frontier { all } => {
            dispatch(&sock, &Request::Frontier { all: *all }, sargs.json, None)
        }
        SessionCmd::Nodes => dispatch(&sock, &Request::Nodes, sargs.json, None),
        SessionCmd::Show { node } => dispatch(
            &sock,
            &Request::Show { node: node.clone() },
            sargs.json,
            None,
        ),
        SessionCmd::Methods {
            nodes,
            frontier,
            pattern,
        } => dispatch(
            &sock,
            &Request::Methods {
                nodes: nodes.clone(),
                frontier: *frontier,
                pattern: pattern.clone(),
            },
            sargs.json,
            None,
        ),
        SessionCmd::Submit { steps, stdin } => {
            let parsed = parse_submit_steps(steps, *stdin).map_err(RunError::Regular)?;
            dispatch(&sock, &Request::Submit { steps: parsed }, sargs.json, None)
        }
        SessionCmd::Auto {
            nodes,
            frontier,
            depth,
            timeout,
        } => dispatch(
            &sock,
            &Request::Auto {
                nodes: nodes.clone(),
                frontier: *frontier,
                depth: *depth,
                timeout_secs: *timeout,
            },
            sargs.json,
            None,
        ),
        SessionCmd::Reset { node } => dispatch(
            &sock,
            &Request::Reset { node: node.clone() },
            sargs.json,
            None,
        ),
        SessionCmd::Checkpoint { name } => dispatch(
            &sock,
            &Request::Checkpoint { name: name.clone() },
            sargs.json,
            None,
        ),
        SessionCmd::Rollback { name } => dispatch(
            &sock,
            &Request::Rollback { name: name.clone() },
            sargs.json,
            None,
        ),
        SessionCmd::Export { out } => dispatch(&sock, &Request::Export, sargs.json, out.as_deref()),
        SessionCmd::History => dispatch(&sock, &Request::History, sargs.json, None),
        SessionCmd::Stop => dispatch(&sock, &Request::Stop, sargs.json, None),
    }
}

fn start_daemon(
    args: &Args,
    sargs: &SessionArgs,
    sock: &Path,
    file: &str,
    idle_timeout: Option<u64>,
) -> Result<i32, RunError> {
    if sock.exists() {
        if std::os::unix::net::UnixStream::connect(sock).is_ok() {
            return Err(RunError::Regular(format!(
                "a session is already running at {}; stop it with `tamarin-rs session stop --socket={}` or pick another --socket",
                sock.display(),
                sock.display()
            )));
        }
        let _ = std::fs::remove_file(sock);
    }

    if !Path::new(file).exists() {
        return Err(RunError::Regular(format!("theory file not found: {file}")));
    }

    let exe = std::env::current_exe()
        .map_err(|e| RunError::Regular(format!("resolve current executable: {e}")))?;
    let log_path = daemon_log_path(sock);
    if let Some(parent) = log_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|e| RunError::Regular(format!("create socket directory: {e}")))?;
    }
    let log_file = std::fs::File::create(&log_path)
        .map_err(|e| RunError::Regular(format!("create daemon log {}: {e}", log_path.display())))?;

    let mut cmd = Command::new(exe);
    cmd.arg("session");
    cmd.arg(format!("--socket={}", sock.display()));
    cmd.arg("serve");
    cmd.arg(file);
    if let Some(t) = idle_timeout {
        cmd.arg(format!("--idle-timeout={t}"));
    }
    // Forward loader & tool flags so the daemon loads the exact same theory.
    for d in &args.defines {
        cmd.arg(format!("-D={d}"));
    }
    for l in &args.lemma_names {
        cmd.arg(format!("--lemma={l}"));
    }
    for r in &args.without_rule {
        cmd.arg(format!("--without-rule={r}"));
    }
    for x in &args.without_restriction {
        cmd.arg(format!("--without-restriction={x}"));
    }
    if args.auto_sources {
        cmd.arg("--auto-sources");
    }
    if let Some(h) = &args.heuristic {
        cmd.arg(format!("--heuristic={h}"));
    }
    if let Some(o) = &args.oracle_name {
        cmd.arg(format!("--oraclename={o}"));
    }
    if args.oracle_only {
        cmd.arg("--oracle-only");
    }
    if let Some(dt) = args.derivcheck_timeout {
        match dt {
            tamarin_theory::deriv_check::DerivCheckTimeout::Disabled => {
                cmd.arg("--derivcheck-timeout=0");
            }
            tamarin_theory::deriv_check::DerivCheckTimeout::Secs(secs) => {
                cmd.arg(format!("--derivcheck-timeout={}", secs.get()));
            }
            tamarin_theory::deriv_check::DerivCheckTimeout::Unbounded => {
                cmd.arg("--derivcheck-timeout=-1");
            }
        }
    }
    if args.no_ndc {
        cmd.arg("--no-ndc");
    }
    if let Some(oc) = args.open_chains {
        cmd.arg(format!("--open-chains={oc}"));
    }
    if let Some(sat) = args.saturation {
        cmd.arg(format!("--saturation={sat}"));
    }
    if let Some(m) = &args.maude_path {
        cmd.arg(format!("--with-maude={m}"));
    }
    if let Some(p) = args.processors {
        cmd.arg(format!("--processors={p}"));
    }
    if let Some(mp) = args.maude_processes {
        cmd.arg(format!("--maude-processes={mp}"));
    }

    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(log_file));

    // Detach into a brand-new session/process group so short-lived tool
    // runners never hang on inherited stdio or kill the daemon when this
    // `session start` command exits.
    #[cfg(unix)]
    unsafe {
        use std::os::unix::process::CommandExt;
        cmd.pre_exec(|| {
            if libc::setsid() == -1 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }

    let mut child = cmd
        .spawn()
        .map_err(|e| RunError::Regular(format!("spawn session daemon: {e}")))?;

    let deadline = Instant::now() + Duration::from_secs(300);
    loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|e| RunError::Regular(format!("check session daemon: {e}")))?
        {
            let log_body = std::fs::read_to_string(&log_path).unwrap_or_default();
            let detail = log_body.trim();
            if detail.is_empty() {
                return Err(RunError::Regular(format!(
                    "session daemon exited early ({status})"
                )));
            }
            return Err(RunError::Regular(format!(
                "session daemon failed ({status}):\n{detail}"
            )));
        }
        if sock.exists()
            && let Ok(resp) = send_request(sock, &Request::Status)
        {
            return handle_response(resp, sargs.json, None, Some(sock));
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            return Err(RunError::Regular(format!(
                "timed out waiting for session daemon at {} (see {})",
                sock.display(),
                log_path.display()
            )));
        }
        std::thread::sleep(Duration::from_millis(25));
    }
}

fn run_serve(
    args: &Args,
    sock: &Path,
    file: &str,
    idle_timeout: Option<u64>,
) -> Result<i32, RunError> {
    // Cap default concurrency so Docker containers reporting host `nproc` do
    // not spawn dozens of Maude processes alongside `SysRetention::KeepAll`.
    let default_workers = args
        .processors
        .unwrap_or_else(|| args.effective_processors().min(DEFAULT_SESSION_MAX_WORKERS))
        .max(1);
    let default_maude = args.maude_processes.unwrap_or(default_workers).max(1);

    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(default_workers)
        .stack_size(64 * 1024 * 1024)
        .thread_name(|i| format!("tamarin-session-rayon-{i}"))
        .build_global();

    let mut serve_args = args.clone();
    serve_args.processors = Some(default_workers);
    serve_args.maude_processes = Some(default_maude);

    let maude_path = serve_args
        .maude_path
        .clone()
        .unwrap_or_else(default_maude_path);
    let (maude_ok, maude_ver) = ensure_maude_for_args(&serve_args, &maude_path);
    if !maude_ok {
        return Err(RunError::Regular(format!(
            "maude not usable at {maude_path:?}"
        )));
    }

    let opts = mk_theory_load_options(&serve_args, maude_path)?;
    let src = std::fs::read_to_string(file)
        .map_err(|e| RunError::Regular(format!("read {file}: {e}")))?;
    let base_dir = Path::new(file).parent().map(Path::to_path_buf);
    let mut parsed = tamarin_server::theory_loader::load_theory(&opts, &src, base_dir)
        .map_err(|e| RunError::Regular(e.render_plain_with_source(file, &src)))?;

    if !serve_args.without_rule.is_empty() || !serve_args.without_restriction.is_empty() {
        let mut dropped_rules: Vec<String> = Vec::new();
        let mut dropped_restrictions: Vec<String> = Vec::new();
        parsed.items.retain(|item| match item {
            tamarin_parser::ast::TheoryItem::Rule(r)
                if serve_args.without_rule.contains(&r.name) =>
            {
                dropped_rules.push(r.name.clone());
                false
            }
            tamarin_parser::ast::TheoryItem::Restriction(x)
                if serve_args.without_restriction.contains(&x.name) =>
            {
                dropped_restrictions.push(x.name.clone());
                false
            }
            _ => true,
        });
        for want in &serve_args.without_rule {
            if !dropped_rules.iter().any(|n| n == want) {
                return Err(RunError::Regular(format!(
                    "--without-rule={want}: no such rule in the theory"
                )));
            }
        }
        for want in &serve_args.without_restriction {
            if !dropped_restrictions.iter().any(|n| n == want) {
                return Err(RunError::Regular(format!(
                    "--without-restriction={want}: no such restriction in the theory"
                )));
            }
        }
    }

    let closed = tamarin_server::theory_loader::close_theory(&opts, parsed, file)
        .map_err(|e| RunError::load(e, file))?;
    let build_info = build_info_for_maude(Some(maude_ver));
    let cli_heuristic = cli_heuristic_from_opts(&opts);
    let initial_lemma = serve_args.lemma_names.first().map(String::as_str);

    let engine = SessionEngine::new(
        file.to_string(),
        closed,
        build_info,
        cli_heuristic,
        opts.parameters,
        initial_lemma,
    )
    .map_err(RunError::Regular)?;

    let timeout = Duration::from_secs(idle_timeout.unwrap_or(DEFAULT_IDLE_TIMEOUT_SECS));
    serve(sock.to_path_buf(), timeout, engine).map_err(RunError::Regular)?;
    Ok(0)
}

fn dispatch(
    sock: &Path,
    req: &Request,
    as_json: bool,
    export_out: Option<&str>,
) -> Result<i32, RunError> {
    let resp = send_request(sock, req).map_err(RunError::Regular)?;
    handle_response(resp, as_json, export_out, None)
}

fn handle_response(
    resp: Response,
    as_json: bool,
    export_out: Option<&str>,
    started_socket: Option<&Path>,
) -> Result<i32, RunError> {
    match resp {
        Response::Err { message } => Err(RunError::Regular(message)),
        Response::Ok { payload } => {
            if as_json {
                let text = serde_json::to_string_pretty(&payload)
                    .expect("session payload always serializes");
                println!("{text}");
                return Ok(0);
            }
            match payload {
                ResponsePayload::Status(info) => {
                    if let Some(sock) = started_socket {
                        println!("session started: {}", sock.display());
                    }
                    print_status(&info);
                }
                ResponsePayload::Frontier(info) => print_frontier(&info),
                ResponsePayload::Nodes(info) => print_nodes(&info),
                ResponsePayload::Show(info) => print_show(&info),
                ResponsePayload::Methods(info) => print_methods(&info),
                ResponsePayload::Submit(info) => print_submit(&info),
                ResponsePayload::Auto(info) => print_auto(&info),
                ResponsePayload::Reset(info) => print_reset(&info),
                ResponsePayload::Checkpoint(info) => print_checkpoint(&info),
                ResponsePayload::Export { theory_text } => {
                    if let Some(path) = export_out {
                        let body = theory_text.strip_suffix('\n').unwrap_or(&theory_text);
                        write_file_with_dirs(path, body).map_err(RunError::GhcException)?;
                        println!("exported theory: {path}");
                    } else {
                        print!("{theory_text}");
                    }
                }
                ResponsePayload::History { entries } => print_history(&entries),
                ResponsePayload::Stopped => println!("session stopped"),
            }
            Ok(0)
        }
    }
}

fn parse_submit_steps(raw_steps: &[String], use_stdin: bool) -> Result<Vec<SubmitPair>, String> {
    let mut pairs = Vec::new();
    for token in raw_steps {
        pairs.push(parse_pair_colon(token)?);
    }
    if use_stdin {
        let mut buf = String::new();
        std::io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("read stdin: {e}"))?;
        for (line_no, raw_line) in buf.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if line.contains(':') {
                for tok in line.split_whitespace() {
                    pairs.push(
                        parse_pair_colon(tok)
                            .map_err(|e| format!("stdin line {}: {e}", line_no + 1))?,
                    );
                }
            } else {
                let parts: Vec<&str> = line.split_whitespace().collect();
                if parts.len() != 2 {
                    return Err(format!(
                        "stdin line {}: expected `<node> <idx>` or `<node>:<idx>`, got {line:?}",
                        line_no + 1
                    ));
                }
                let index = parts[1].parse::<usize>().map_err(|_| {
                    format!(
                        "stdin line {}: invalid method index {:?}",
                        line_no + 1,
                        parts[1]
                    )
                })?;
                pairs.push(SubmitPair {
                    node: parts[0].to_string(),
                    index,
                });
            }
        }
    }
    if pairs.is_empty() {
        return Err(
            "submit requires at least one `<node>:<idx>` argument or `--stdin` input".to_string(),
        );
    }
    Ok(pairs)
}

fn parse_pair_colon(tok: &str) -> Result<SubmitPair, String> {
    let Some((node, idx_str)) = tok.split_once(':') else {
        return Err(format!(
            "expected `<node>:<idx>` (e.g. `n0:0`), got {tok:?}"
        ));
    };
    let index = idx_str
        .parse::<usize>()
        .map_err(|_| format!("invalid method index in {tok:?}"))?;
    Ok(SubmitPair {
        node: node.to_string(),
        index,
    })
}

fn print_status(info: &StatusInfo) {
    println!("theory: {} ({})", info.theory, info.input_file);
    println!(
        "active: {} ({}) — {} ({} steps, {} open)",
        info.active_lemma, info.quantifier, info.verdict, info.proof_steps, info.open_obligations
    );
    if info.unfinishable_leaves > 0 {
        println!(
            "warning: {} unfinishable leaf(s) (reducible operators in subterms)",
            info.unfinishable_leaves
        );
    }
    if !info.checkpoints.is_empty() {
        println!("checkpoints: {}", info.checkpoints.join(", "));
    }
    println!("lemmas:");
    for l in &info.lemmas {
        let marker = if l.active { "*" } else { " " };
        println!(
            "  {marker} {} ({}): {} (open: {}, steps: {})",
            l.name, l.quantifier, l.verdict, l.open_obligations, l.proof_steps
        );
    }
}

fn print_frontier(info: &FrontierInfo) {
    println!(
        "lemma {} ({}): {} ({} open)",
        info.lemma,
        info.quantifier,
        info.verdict,
        info.rows.len()
    );
    if info.unfinishable_leaves > 0 {
        println!(
            "warning: {} unfinishable leaf(s) — empty frontier does NOT mean verified",
            info.unfinishable_leaves
        );
    }
    if info.rows.is_empty() {
        if info.decided {
            println!("  (lemma decided; pass --all to inspect skipped sorry leaves)");
        }
        return;
    }
    println!(
        "{:<6} {:<5} {:<14} {:<5} branch",
        "id", "depth", "kind", "goals"
    );
    for r in &info.rows {
        println!(
            "{:<6} {:<5} {:<14} {:<5} {}",
            r.id, r.depth, r.kind, r.open_goals, r.branch
        );
    }
}

fn print_nodes(info: &NodesInfo) {
    println!(
        "lemma {}: {} ({} nodes)",
        info.lemma,
        info.verdict,
        info.rows.len()
    );
    println!(
        "{:<6} {:<6} {:<5} {:<9} {:<13} {:<5} {:<24} applied",
        "id", "parent", "depth", "kind", "status", "open", "branch"
    );
    for r in &info.rows {
        let parent = r.parent.as_deref().unwrap_or("-");
        println!(
            "{:<6} {:<6} {:<5} {:<9} {:<13} {:<5} {:<24} {}",
            r.id, parent, r.depth, r.kind, r.status, r.n_open_below, r.branch, r.applied
        );
    }
}

fn print_show(info: &ShowInfo) {
    println!(
        "node {} (lemma {}, depth {}, status {}, open={})",
        info.id, info.lemma, info.depth, info.status, info.open
    );
    println!("branch: {}", info.branch);
    println!("applied: {}", info.applied);
    println!("\nformulas ({}):", info.formulas.len());
    for f in &info.formulas {
        println!("  {f}");
    }
    println!("\nopen goals ({}):", info.open_goals.len());
    for g in &info.open_goals {
        println!("  {g}");
    }
    println!("\napplicable methods ({}):", info.applicable_methods.len());
    for m in &info.applicable_methods {
        if m.explanation.is_empty() {
            println!("  [{:>2}] {}", m.idx, m.method);
        } else {
            println!("  [{:>2}] {}   // {}", m.idx, m.method, m.explanation);
        }
    }
    println!("\nconstraint system:\n{}", info.constraint_system);
}

fn print_methods(info: &MethodsInfo) {
    if info.rows.is_empty() {
        println!("(no matching applicable methods)");
        return;
    }
    println!("{:<6} {:<4} method", "node", "idx");
    for r in &info.rows {
        if r.explanation.is_empty() {
            println!("{:<6} {:<4} {}", r.node, r.idx, r.method);
        } else {
            println!(
                "{:<6} {:<4} {}   // {}",
                r.node, r.idx, r.method, r.explanation
            );
        }
    }
}

fn print_submit(info: &SubmitInfo) {
    for r in &info.results {
        if !r.committed {
            println!(
                "skipped {}: {}",
                r.node,
                r.note.as_deref().unwrap_or("not committed")
            );
            continue;
        }
        println!("applied {} on {}:", r.method, r.node);
        if r.children.is_empty() {
            println!("  (closed)");
        } else {
            for c in &r.children {
                let open_tag = if c.open { "open" } else { &c.status };
                println!("  -> {:<6} {:<13} {}", c.id, open_tag, c.case);
            }
        }
    }
    println!(
        "lemma {}: {} ({} open)",
        info.lemma, info.verdict, info.open_obligations
    );
}

fn print_auto(info: &AutoInfo) {
    for r in &info.results {
        println!(
            "auto {}: {} (+{} steps, {} open: [{}])",
            r.node,
            r.status,
            r.steps_added,
            r.new_open_nodes.len(),
            r.new_open_nodes.join(", ")
        );
    }
    println!(
        "lemma {}: {} ({} open)",
        info.lemma, info.verdict, info.open_obligations
    );
}

fn print_reset(info: &ResetInfo) {
    println!(
        "reset {} (evicted {} descendants) -> lemma {}: {} ({} open)",
        info.node, info.evicted_descendants, info.lemma, info.verdict, info.open_obligations
    );
}

fn print_checkpoint(info: &CheckpointInfo) {
    println!(
        "checkpoint {:?} {} for lemma {} ({}, {} open)",
        info.name, info.action, info.lemma, info.verdict, info.open_obligations
    );
}

fn print_history(entries: &[HistoryEntry]) {
    if entries.is_empty() {
        println!("(no mutations recorded)");
        return;
    }
    for e in entries {
        let p = if e.path.is_empty() {
            "(root)".to_string()
        } else {
            e.path.join("/")
        };
        println!(
            "#{:>3} {:<10} {} @ {} : {}",
            e.seq, e.op, e.lemma, p, e.detail
        );
    }
}
