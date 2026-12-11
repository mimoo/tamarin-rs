//! End-to-end tests for `tamarin-rs session` (stateful interactive proof-tree CLI).
//!
//! Exercises the real detached Unix-socket daemon + client binary against
//! Maude 3.5.1: interactive stepping, parallel batch `submit --stdin`,
//! `methods --frontier --match`, `auto` subtree grafting with `KeepAll`,
//! `reset` + `checkpoint` + `rollback` with strictly monotonic node IDs,
//! decided-lemma frontier suppression, multi-lemma switching, `--without-restriction`
//! forwarding, and `.spthy` `export` round-trip replay.

mod common;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use common::{fixture, maude_available, run_binary};

struct SessionGuard {
    dir: PathBuf,
    socket: PathBuf,
}

impl SessionGuard {
    fn new(name: &str) -> Self {
        let pid = std::process::id();
        // Keep socket path short (well under Linux's 108-byte sun_path limit).
        let dir = std::env::temp_dir().join(format!("trs_sess_{pid}_{name}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let socket = dir.join("s.sock");
        Self { dir, socket }
    }

    fn sock_flag(&self) -> String {
        format!("--socket={}", self.socket.display())
    }

    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let mut full = vec!["session".to_string(), self.sock_flag()];
        full.extend(args.iter().map(|s| (*s).to_string()));
        let refs: Vec<&str> = full.iter().map(String::as_str).collect();
        run_binary(&refs, &[])
    }

    fn run_json(&self, args: &[&str]) -> serde_json::Value {
        let mut full = vec![
            "session".to_string(),
            self.sock_flag(),
            "--json".to_string(),
        ];
        full.extend(args.iter().map(|s| (*s).to_string()));
        let refs: Vec<&str> = full.iter().map(String::as_str).collect();
        let (rc, stdout, stderr) = run_binary(&refs, &[]);
        assert_eq!(
            rc, 0,
            "session {args:?} failed (rc={rc}):\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("invalid JSON for {args:?}: {e}\n{stdout}"))
    }

    fn run_with_stdin(&self, args: &[&str], stdin_data: &str) -> (i32, String, String) {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
        cmd.arg("session").arg(self.sock_flag()).args(args);
        if let Some(m) = common::maude_arg() {
            cmd.arg(m);
        }
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn tamarin-rs session");
        child
            .stdin
            .as_mut()
            .expect("stdin")
            .write_all(stdin_data.as_bytes())
            .expect("write stdin");
        let out = child.wait_with_output().expect("wait");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for SessionGuard {
    fn drop(&mut self) {
        if self.socket.exists() {
            let _ = self.run(&["stop"]);
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn parse_node_num(id: &str) -> u64 {
    id.strip_prefix('n')
        .expect("node id starts with n")
        .parse()
        .expect("numeric suffix")
}

/// Interactive stepping from root to verified proof, then exporting `.spthy`
/// and confirming it replays cleanly with 0 open obligations.
#[test]
fn interactive_step_export_and_replay_round_trip() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("roundtrip");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");

    let started = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);
    assert_eq!(
        started["active_lemma"],
        "transitioned_state_was_initialized"
    );
    assert_eq!(started["decided"], false);
    assert_eq!(started["open_obligations"], 1);

    // Inspect frontier and full local context of n0.
    let fr = s.run_json(&["frontier"]);
    let rows = fr["rows"].as_array().expect("frontier rows");
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["id"], "n0");

    let shown = s.run_json(&["show", "n0"]);
    assert_eq!(shown["id"], "n0");
    assert_eq!(shown["open"], true);
    assert!(
        !shown["applicable_methods"]
            .as_array()
            .expect("methods")
            .is_empty(),
        "n0 must have applicable proof methods"
    );
    assert!(
        !shown["constraint_system"].as_str().unwrap_or("").is_empty(),
        "show must render constraint system"
    );

    // Step interactively by repeatedly picking method 0 on the open frontier.
    for _ in 0..12 {
        let fr = s.run_json(&["frontier"]);
        if fr["decided"].as_bool() == Some(true) {
            break;
        }
        let ids: Vec<String> = fr["rows"]
            .as_array()
            .expect("rows")
            .iter()
            .map(|r| format!("{}:0", r["id"].as_str().expect("id")))
            .collect();
        let mut argv = vec!["submit"];
        let id_refs: Vec<&str> = ids.iter().map(String::as_str).collect();
        argv.extend(id_refs);
        let _ = s.run_json(&argv);
    }

    let final_st = s.run_json(&["status"]);
    assert_eq!(final_st["verdict"], "verified");
    assert_eq!(final_st["decided"], true);
    assert_eq!(final_st["open_obligations"], 0);

    // History records the committed steps.
    let hist = s.run_json(&["history"]);
    assert!(
        !hist["entries"].as_array().expect("entries").is_empty(),
        "history must record submitted steps"
    );

    // Export to `.spthy` and verify via standalone `tamarin-rs` replay + `--proof-diagnostics`.
    let exported = s.dir.join("proved.spthy");
    let out_flag = format!("-o={}", exported.display());
    let (rc, _, stderr) = s.run(&["export", &out_flag]);
    assert_eq!(rc, 0, "export failed:\n{stderr}");
    assert!(Path::new(&exported).exists());

    let diag_report = s.dir.join("diag.json");
    let (drc, dstdout, dstderr) = run_binary(
        &[
            &format!("--proof-diagnostics={}", diag_report.display()),
            "--lemma=transitioned_state_was_initialized",
        ],
        &[exported.as_path()],
    );
    assert_eq!(
        drc, 0,
        "exported proof should replay with 0 open states:\nstdout:\n{dstdout}\nstderr:\n{dstderr}"
    );

    // Stop removes the socket cleanly.
    let (stop_rc, _, stop_err) = s.run(&["stop"]);
    assert_eq!(stop_rc, 0, "stop failed:\n{stop_err}");
    assert!(!s.socket.exists(), "socket must be removed after stop");
}

/// `auto` with `--depth=1` grafts a subtree whose nodes keep their `System`
/// (`SysRetention::KeepAll`), allowing subsequent `show`, `methods --frontier`,
/// `submit --stdin`, and `auto --frontier` on those grafted nodes.
#[test]
fn auto_preserves_systems_and_batch_stdin_submit_works() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("auto_batch");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");

    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);

    // Bound depth=1 so `auto` expands partially and leaves open grafted nodes.
    let auto1 = s.run_json(&["auto", "n0", "--depth=1"]);
    assert_eq!(auto1["results"][0]["node"], "n0");

    // Verify `methods --frontier` works on the grafted open nodes (KeepAll!).
    let methods = s.run_json(&["methods", "--frontier"]);
    let mrows = methods["rows"].as_array().expect("method rows");
    if !mrows.is_empty() {
        // Pick the first method for each unique frontier node and pipe via `--stdin`.
        let mut seen = std::collections::BTreeSet::new();
        let mut stdin_lines = String::new();
        for r in mrows {
            let node = r["node"].as_str().expect("node");
            let idx = r["idx"].as_u64().expect("idx");
            if seen.insert(node.to_string()) {
                stdin_lines.push_str(&format!("{node} {idx}\n"));
            }
        }
        let (rc, stdout, stderr) = s.run_with_stdin(&["submit", "--stdin", "--json"], &stdin_lines);
        assert_eq!(
            rc, 0,
            "submit --stdin failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
    }

    // Finish any remaining open obligations with `auto --frontier`.
    let fr = s.run_json(&["frontier"]);
    if !fr["rows"].as_array().expect("rows").is_empty() {
        let _ = s.run_json(&["auto", "--frontier", "--timeout=30"]);
    }
    let st = s.run_json(&["status"]);
    assert_eq!(st["verdict"], "verified");
    assert_eq!(st["open_obligations"], 0);
}

/// `reset`, `checkpoint`, and `rollback` preserve node ID monotonicity:
/// evicted IDs become stale and post-rollback IDs never collide with them.
#[test]
fn checkpoint_rollback_and_reset_keep_node_ids_strictly_monotonic() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("ckpt");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");
    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);

    // Save checkpoint at root n0.
    let cp = s.run_json(&["checkpoint", "at_root"]);
    assert_eq!(cp["action"], "saved");

    // Step n0 -> produces child(ren) with IDs >= n1.
    let sub1 = s.run_json(&["submit", "n0:0"]);
    let first_children: Vec<String> = sub1["results"][0]["children"]
        .as_array()
        .expect("children")
        .iter()
        .map(|c| c["id"].as_str().expect("id").to_string())
        .collect();
    assert!(!first_children.is_empty(), "n0:0 must produce children");
    let max_id_before_reset = first_children
        .iter()
        .map(|id| parse_node_num(id))
        .max()
        .unwrap();

    // Reset n0 -> old children are evicted and rejected as stale.
    let rst = s.run_json(&["reset", "n0"]);
    assert!(rst["evicted_descendants"].as_u64().unwrap() >= 1);
    let (stale_rc, _, stale_err) = s.run(&["show", &first_children[0]]);
    assert_ne!(stale_rc, 0, "evicted node id must fail");
    assert!(stale_err.contains("stale") || stale_err.contains("unknown"));

    // Stepping n0 again allocates strictly fresh IDs (> max_id_before_reset).
    let sub2 = s.run_json(&["submit", "n0:0"]);
    let second_child = sub2["results"][0]["children"][0]["id"]
        .as_str()
        .expect("id");
    assert!(
        parse_node_num(second_child) > max_id_before_reset,
        "post-reset id {second_child} must be > n{max_id_before_reset}"
    );
    let max_id_before_rollback = parse_node_num(second_child);

    // Rollback to `at_root` restores n0 as open without rewinding `next_id`.
    let rb = s.run_json(&["rollback", "at_root"]);
    assert_eq!(rb["action"], "restored");
    assert_eq!(rb["open_obligations"], 1);

    let sub3 = s.run_json(&["submit", "n0:0"]);
    let third_child = sub3["results"][0]["children"][0]["id"]
        .as_str()
        .expect("id");
    assert!(
        parse_node_num(third_child) > max_id_before_rollback,
        "post-rollback id {third_child} must not reuse discarded IDs"
    );

    // Duplicate target node in one batch is rejected cleanly.
    let dup_arg = format!("{third_child}:0");
    let (dup_rc, _, dup_err) = s.run(&["submit", &dup_arg, &dup_arg]);
    assert_ne!(dup_rc, 0);
    assert!(dup_err.contains("duplicate"), "{dup_err}");
}

/// Multi-lemma switching, decided-lemma frontier suppression (with `--all`
/// escape hatch), and `export` preserving untouched stored proofs.
#[test]
fn decided_lemma_frontier_suppression_and_export_preserves_stored_proofs() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("decided");

    // Prove `decided_siblings.spthy` first so it carries a complete stored proof.
    let proved = s.dir.join("decided_proved.spthy");
    let (prc, _, perr) = run_binary(
        &["--prove", &format!("-o={}", proved.display())],
        &[&fixture("decided_siblings.spthy")],
    );
    assert_eq!(prc, 0, "prove fixture failed:\n{perr}");

    let st = s.run_json(&["start", proved.to_str().expect("utf8")]);
    assert_eq!(st["verdict"], "verified");
    assert_eq!(st["decided"], true);
    assert_eq!(st["open_obligations"], 0);

    // Default `frontier` suppresses skipped sorry siblings of a decided exists-trace lemma.
    let fr = s.run_json(&["frontier"]);
    assert!(
        fr["rows"].as_array().expect("rows").is_empty(),
        "decided lemma frontier must be empty by default"
    );
    // `--all` reveals the raw skipped sorry siblings.
    let fr_all = s.run_json(&["frontier", "--all"]);
    assert!(
        !fr_all["rows"].as_array().expect("rows").is_empty(),
        "--all must expose raw skipped sorry siblings"
    );

    // Also test multi-lemma switching + export preserving untouched stored proofs.
    let _ = s.run(&["stop"]);
    let s2 = SessionGuard::new("preserve");
    let stored = s2.dir.join("two_lemmas_proved.spthy");
    let (rc2, _, err2) = run_binary(
        &["--prove", &format!("-o={}", stored.display())],
        &[&fixture("state_audit.spthy")],
    );
    assert_eq!(rc2, 0, "prove state_audit failed:\n{err2}");

    // Start on only `transitioned_state_was_initialized` (leaving the other 3 lemmas untouched).
    let _ = s2.run_json(&[
        "start",
        stored.to_str().expect("utf8"),
        "--lemma=transitioned_state_was_initialized",
    ]);
    let switched = s2.run_json(&["lemma", "transition_is_executable"]);
    assert_eq!(switched["active_lemma"], "transition_is_executable");
    assert_eq!(switched["verdict"], "verified");

    // Export and verify ALL four lemmas (including the 2 never loaded into the session)
    // still have their stored proofs intact.
    let reexported = s2.dir.join("reexported.spthy");
    let (erc, _, eerr) = s2.run(&["export", &format!("-o={}", reexported.display())]);
    assert_eq!(erc, 0, "export failed:\n{eerr}");
    let body = std::fs::read_to_string(&reexported).expect("read reexported");
    assert!(
        !body.contains("by sorry"),
        "export must not clobber untouched stored proofs to `by sorry`:\n{body}"
    );
}

/// `--without-restriction` forwards cleanly through `session start`, turning a
/// verified safety lemma into a falsified one when `auto` runs.
#[test]
fn session_start_forwards_without_restriction_flag() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("ablation");
    let theory_pb = s.dir.join("ablation.spthy");
    std::fs::write(
        &theory_pb,
        r#"theory SessionAblation
begin
restriction Guard:
  "All x #i. Reassign(x) @i ==> x = 'clean'"
rule Create:
  [ Fr(~a) ] --[ Created(~a) ]-> [ Acct(~a, 'dirty'), Acct(~a, 'clean') ]
rule Reassign:
  [ Acct(a, state) ] --[ Reassign(state), Adopted(state) ]-> [ ]
lemma only_clean_is_adopted:
  all-traces "All s #i. Adopted(s) @i ==> s = 'clean'"
end
"#,
    )
    .expect("write ablation theory");
    let theory = theory_pb.to_str().expect("utf8");

    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=only_clean_is_adopted",
        "--without-restriction=Guard",
    ]);
    let auto = s.run_json(&["auto", "n0", "--timeout=30"]);
    assert_eq!(auto["verdict"], "falsified - found trace");
    assert_eq!(auto["decided"], true);
}

/// `session --help` renders cleanly (no clap global-arg panic) and rejects
/// batch-only flags.
#[test]
fn session_help_and_batch_flag_conflict() {
    let (rc, stdout, stderr) = run_binary(&["session", "--help"], &[]);
    assert_eq!(rc, 0, "session --help failed:\n{stderr}");
    for needle in [
        "start",
        "frontier",
        "methods",
        "submit",
        "submit-auto",
        "auto",
        "export",
        "stop",
    ] {
        assert!(stdout.contains(needle), "help missing {needle}:\n{stdout}");
    }

    let (crc, _, cerr) = run_binary(&["--parse-only", "session", "status"], &[]);
    assert_eq!(crc, 2, "batch flag with session must exit 2");
    assert!(cerr.contains("batch-mode flag"), "{cerr}");
}

/// Fixed-string `--match` (including unescaped parentheses), `--regex`,
/// `--first`, `--limit`, and `frontier --match/--limit` with `total_rows`.
#[test]
fn methods_and_frontier_filtering_fixed_string_and_limits() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("filters");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");

    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);
    // Step past simplify so we have `solve( ... )` methods containing parentheses.
    let _ = s.run_json(&["submit", "n0:0"]);

    // Fixed-string `--match` matches literal `(` without regex escaping.
    let fixed = s.run_json(&["methods", "--frontier", "--match=solve("]);
    let fixed_rows = fixed["rows"].as_array().expect("rows");
    assert!(
        !fixed_rows.is_empty(),
        "fixed-string --match='solve(' must match solve(...) methods"
    );
    assert_eq!(
        fixed["total_rows"].as_u64().unwrap() as usize,
        fixed_rows.len()
    );

    // `--regex` opts into regular expression matching; invalid regex is rejected.
    let regex_ok = s.run_json(&["methods", "--frontier", "--regex", "--match=^solve\\("]);
    assert!(
        !regex_ok["rows"].as_array().expect("rows").is_empty(),
        "--regex must match ^solve\\("
    );
    let (bad_rc, _, bad_err) = s.run(&["methods", "--frontier", "--regex", "--match=solve("]);
    assert_ne!(bad_rc, 0, "unclosed group under --regex must fail");
    assert!(bad_err.contains("regex"), "{bad_err}");

    // `--limit=1` caps returned rows while preserving `total_rows`.
    let limited = s.run_json(&["methods", "--frontier", "--limit=1"]);
    assert_eq!(limited["rows"].as_array().expect("rows").len(), 1);
    assert!(limited["total_rows"].as_u64().unwrap() >= 1);

    // `frontier --match` filters branch paths and `--limit` caps output.
    let fr = s.run_json(&["frontier", "--match=(single-case)", "--limit=1"]);
    assert_eq!(fr["rows"].as_array().expect("rows").len(), 1);
    assert_eq!(fr["total_rows"].as_u64().unwrap(), 1);
    let fr_none = s.run_json(&["frontier", "--match=nonexistent_branch_xyz"]);
    assert!(fr_none["rows"].as_array().expect("rows").is_empty());
    assert_eq!(fr_none["total_rows"].as_u64().unwrap(), 0);
}

/// Canopy-style `submit-auto` drives a lemma to `verified` via prioritized
/// fixed-string method matchers, honors `--only-closed`, and exports a proof
/// that replays cleanly.
#[test]
fn submit_auto_closes_proof_and_respects_only_closed() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("subauto");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");

    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);

    // `--only-closed` with a pattern that only matches `simplify` must leave the
    // tree untouched (discarding the incomplete 1-step expansion).
    let disc = s.run_json(&[
        "submit-auto",
        "n0",
        "-p",
        "simplify",
        "--only-closed",
        "--max-steps=10",
    ]);
    assert_eq!(disc["results"][0]["committed"], false);
    assert_eq!(disc["results"][0]["stop_reason"], "only_closed_discarded");
    let st_after_disc = s.run_json(&["status"]);
    assert_eq!(st_after_disc["proof_steps"], 1);
    assert_eq!(st_after_disc["open_obligations"], 1);

    // Prioritized matchers drive the whole lemma to `verified` in one command.
    let proved = s.run_json(&[
        "submit-auto",
        "--frontier",
        "-p",
        "simplify",
        "-p",
        "Transitioned(",
        "-p",
        "Live(",
        "--max-steps=32",
        "--max-depth=12",
        "--timeout=15",
    ]);
    assert_eq!(proved["verdict"], "verified");
    assert_eq!(proved["decided"], true);
    assert_eq!(proved["open_obligations"], 0);
    assert_eq!(proved["targets_closed"], 1);
    assert!(proved["total_steps_applied"].as_u64().unwrap() >= 2);

    // Export and verify clean replay.
    let exported = s.dir.join("subauto_proved.spthy");
    let (erc, _, eerr) = s.run(&["export", &format!("-o={}", exported.display())]);
    assert_eq!(erc, 0, "export failed:\n{eerr}");
    let diag = s.dir.join("subauto_diag.json");
    let (drc, _, dstderr) = run_binary(
        &[
            &format!("--proof-diagnostics={}", diag.display()),
            "--lemma=transitioned_state_was_initialized",
        ],
        &[exported.as_path()],
    );
    assert_eq!(drc, 0, "replay failed:\n{dstderr}");
}

/// `auto` honors global `--bound` (rejecting `--depth` + `--bound` together),
/// stops early once a lemma is decided, and discards incomplete timed-out runs
/// unless `--keep-partial` or `--depth` is passed.
#[test]
fn auto_bound_fallback_conflict_and_early_stop() {
    if !maude_available() {
        return;
    }
    let s = SessionGuard::new("autobound");
    let theory_pb = fixture("state_audit.spthy");
    let theory = theory_pb.to_str().expect("utf8");

    let _ = s.run_json(&[
        "start",
        theory,
        "--lemma=transitioned_state_was_initialized",
    ]);

    // Passing both `--depth` and `--bound` must fail cleanly.
    let (crc, _, cerr) = s.run(&["auto", "n0", "--depth=1", "--bound=1"]);
    assert_ne!(crc, 0, "--depth + --bound together must error");
    assert!(
        cerr.contains("--depth") && cerr.contains("--bound"),
        "{cerr}"
    );

    // Global `--bound=1` maps to `auto --depth=1` instead of being silently ignored.
    let bounded = s.run_json(&["auto", "n0", "--bound=1"]);
    assert_eq!(bounded["results"][0]["committed"], true);
    assert_eq!(bounded["verdict"], "analysis incomplete");

    // Incomplete timed-out run without `--depth` is discarded by default and
    // leaves the tree untouched; `--keep-partial` retains it.
    let _ = s.run(&["stop"]);
    let s2 = SessionGuard::new("autodisc");
    let loop_pb = s2.dir.join("loop.spthy");
    std::fs::write(
        &loop_pb,
        r#"theory AutoLoop
begin
builtins: hashing
rule Step:
  [ Loop(x) ] --> [ Loop(h(x)) ]
rule Goal:
  [ Loop(x) ] --[ Reached(x) ]-> [ ]
lemma never_reached:
  all-traces "All x #i. Reached(x) @i ==> F"
end
"#,
    )
    .expect("write loop theory");
    let _ = s2.run_json(&["start", loop_pb.to_str().expect("utf8")]);
    let disc = s2.run_json(&["auto", "n0", "--timeout=1"]);
    assert_eq!(
        disc["results"][0]["committed"], false,
        "incomplete auto run without --depth/--keep-partial must be discarded: {disc}"
    );
    let st_after_disc = s2.run_json(&["status"]);
    assert_eq!(
        st_after_disc["proof_steps"], 1,
        "discarded auto run must not pollute the proof tree"
    );
    let kept = s2.run_json(&["auto", "n0", "--timeout=1", "--keep-partial"]);
    assert_eq!(
        kept["results"][0]["committed"], true,
        "--keep-partial must retain the incomplete subtree: {kept}"
    );
    let st_after_kept = s2.run_json(&["status"]);
    assert!(
        st_after_kept["proof_steps"].as_u64().unwrap() > 1,
        "--keep-partial must graft steps into the proof tree"
    );
}
