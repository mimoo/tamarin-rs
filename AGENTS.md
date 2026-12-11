# AGENTS.md

Guidance for coding agents working on or running the `mimoo/tamarin-rs` (`zksec`) fork.

## Branch model and rebase discipline

- `main` mirrors upstream `kmilner/tamarin-rs/main`. Keep it fast-forwardable.
- `zksec` carries ZKSec-specific additions rebased cleanly on top of `main`.
- Keep new ZKSec functionality isolated in dedicated modules and test files so future upstream rebases stay small. Touch upstream-owned files (`cli.rs`, `run.rs`, `tamarin-theory`) only at thin integration seams.
- Never alter upstream `tamarin-prover` submodule commits independently of `main`.

## ZKSec additions (beyond upstream)

| Feature | Implementation | Tests |
| --- | --- | --- |
| `--state-audit=FILE` | `crates/tamarin-prover/src/state_audit.rs` | `state_audit_tests.rs`, `tests/state_audit.rs` |
| `--proof-diagnostics=FILE` | `crates/tamarin-prover/src/proof_diagnostics.rs`, `crates/tamarin-theory/src/proof_diagnostics.rs` | `proof_diagnostics_tests.rs`, `tests/proof_diagnostics.rs` |
| `--lemma-timeout=SECS` | `crates/tamarin-prover/src/run.rs`, `crates/tamarin-theory/src/constraint/solver/search.rs` | `tests/lemma_timeout.rs` |
| `--without-rule` / `--without-restriction` | `crates/tamarin-prover/src/cli.rs`, `crates/tamarin-prover/src/run.rs` | `tests/without_ablation.rs` |
| `session` interactive daemon + `submit-auto` | `crates/tamarin-prover/src/session/{mod,protocol,engine,daemon}.rs` | `tests/session.rs` |

See `README.md` for user-facing CLI syntax and flags.

## Invariants

- **Haskell CLI parity:** Do not break existing flag names, `=`-only value parsing, or exit codes tested by `crates/tamarin-prover/src/cli_tests.rs`, `tests/help_output.rs`, `tests/cli_e2e.rs`, and `tests/fixtures/cli_refs/cases.tsv`. Batch-only flags must reject subcommands (`interactive`, `session`, etc.) with exit 2.
- **Report parity gate:** `--state-audit` and `--proof-diagnostics` mirror the Haskell fork's JSON schema and exit codes (0/2/3/1 and 0/4). Run `scripts/zksec_report_gate.sh` when changing either format.
- **Oracle reverification:** `tamarin-rs` is an LLM-assisted Rust port. Always replay exported `.spthy` proofs under Haskell `tamarin-prover` (without `--prove`) before treating a `verified` verdict as final, and diff lemma statements against the source theory.
- **`session` engine invariants:**
  - Build `ProverSession` with `SysRetention::KeepAll` so grafted subtrees remain inspectable and steppable.
  - Keep node IDs (`n0`, `n1`, ...) session-global and strictly monotonic; never reuse evicted IDs across `reset` or `rollback`.
  - Pre-warm source caches on the caller thread before parallel Rayon execution (`submit`, `submit-auto`), and use `maude_pool.try_acquire_ready()` (never blocking `acquire()`) inside Rayon workers to avoid pool deadlock.
  - Install `DeadlineGuard::install(deadline)` inside bounded worker executions (`submit-auto`) so `exec_proof_method` and `build_children` honor timeouts.
  - Unlink the Unix socket before flushing the `Stopped` response so callers never race on socket removal.

## Build and verification

Prerequisites: Rust >= 1.96, Maude 3.5.1 on `PATH`, and `MAUDE_LIB` pointing to Maude's `.maude` files. See `docs/DEVELOPMENT.md` and `TESTING.md` for full environment setup.

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --profile ci -p tamarin-prover \
  --test session --test state_audit --test proof_diagnostics \
  --test lemma_timeout --test without_ablation --test help_output --test cli_e2e
```

For full workspace checks, run `make check` and `make test`.

## Driving `tamarin-rs` on hard proofs

1. Bound initial runs with `--prove --lemma-timeout=30 --proof-diagnostics=diag.json -o=proof.spthy`.
2. Fix unresolved partial deconstructions first (`--auto-sources` or a `[sources]` lemma).
3. On a stalling lemma, start `tamarin-rs session start model.spthy --lemma=NAME` and inspect `frontier --limit=20`, `show <node>`, and `methods --frontier --match='...' --first`.
4. If a `(loop breaker)` state fact or counter repeats, add a `[reuse]` helper lemma and re-run `--prove`.
5. If goal ordering is the bottleneck, `checkpoint`, test an ordering with `submit`, then apply it across sibling leaves with `submit-auto --frontier -p '<outer-predicate>' ... --max-steps=64 --timeout=15` (anchor `-p` to the outer predicate; avoid unqualified loop breakers) and mop up trivial leaves with `auto --frontier --timeout=10`.
6. Export with `session export -o=proof.spthy`, stop the daemon, and replay under `tamarin-prover proof.spthy`.
