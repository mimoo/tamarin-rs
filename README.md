# tamarin-prover (Rust port)

A Rust port of the [Tamarin Prover](https://tamarin-prover.com/), a tool
for analysing security protocols. It aims to reproduce the Haskell prover's
output exactly, with faster proof search and lower memory use.

The port supports batch proving and the interactive web GUI, including SAPIC
and accountability. Observational equivalence (`--diff`) and ProVerif / DeepSec
exports are not yet implemented.

**Always reverify generated proofs with the Haskell tamarin-prover.** This port was
translated with extensive LLM assistance; don't rely on its results alone.
That said, for many theories it is still faster to prove using tamarin-rs and
verify the result with tamarin-prover than it is to prove directly in
tamarin-prover.

## Quick start

Build prerequisites: Rust 1.96 or later, Node.js (22.12+ or 24+), npm, Git, Bash, and Make.
You will also need Maude to run the prover and Graphviz for server-rendered graphs,
see the [Tamarin manual installation instructions](https://tamarin-prover.com/manual/master/book/002_installation.html).


```bash
make install
tamarin-rs --prove theory.spthy
tamarin-rs interactive /path/to/theories
```

`make install` installs a release build to `~/.local/bin/tamarin-rs` by default, you may
have to add it to your PATH if it is not already (or just use the full path directly).

See the [build and development guide](docs/DEVELOPMENT.md) for custom install
paths, frontend development, and the Haskell test build.

## batch-tamarin

Set a [batch-tamarin](https://github.com/tamarin-prover/batch-tamarin) recipe's
`tamarin_versions.<alias>.path` to `tamarin-rs` or its full path. Its generated
`+RTS -N<cores> -RTS` arguments work automatically, setting the worker count
just like `--processors=<cores>`. The `-M<size>` RTS option is also accepted
as an alias for `--memory-limit` (see below); other RTS options are rejected.
batch-tamarin handles memory limits and timeouts itself. Tested with
batch-tamarin 1.2.0.

## Memory limits

For batch runs on Linux and macOS, `--memory-limit=<size>` (or `+RTS -M<size> -RTS`)
sets a threshold for the combined memory of the prover and its Maude helpers:
RSS on Linux, physical footprint on macOS. For example, `--memory-limit=4GiB`.
The job stops when sampled usage
exceeds the threshold. Usage can overshoot between samples; unfinished
proofs are lost. See [memory-limit behavior and limitations](docs/PERFORMANCE.md#memory-limits).

## Checking proofs

With the Haskell `tamarin-prover` installed, this helper proves a theory with
Rust and rechecks the result with Haskell:

```bash
./prove_and_reverify.sh theory.spthy > proof.spthy
```

Use the pinned Haskell build for replay. Tamarin 1.12.0 cannot replay some
proofs produced by this port. See the [compatibility notes](docs/STATUS.md#proof-reverification).

## Status and performance

- **Compatibility:** parity gates cover the proof and web corpora,
  with stored-proof replay checked by focused regressions. See
  [coverage and remaining differences](docs/STATUS.md).
- **Performance:** The eight-theory x86_64 Linux benchmark measured a
  3.3–71× speedup (median 17×) over the pinned upstream Tamarin build at 1, 4,
  and 16 cores. On one core, Rust used 45–94% less peak memory, with a median
  reduction of 88%. See [results and methodology](docs/PERFORMANCE.md).
- **Development:** `make check` runs formatting and Clippy; `make test` runs
  the Rust tests. See [TESTING.md](TESTING.md) for parity and browser tests,
  and the [script reference](scripts/README.md) for individual tools.

## State-transition audit mode

`--state-audit` is a ZKSec-branch addition — it has no counterpart in
upstream Tamarin. It proves the selected lemmas and writes one structured
result per lemma instead of dumping the closed theory, for auditing security
properties over on-chain state transitions in CI:

```sh
tamarin-rs --state-audit=state-audit.json --quit-on-warning model.spthy
```

`--state-audit` implies `--prove`, replaces the theory dump and the
`summary of summaries:` block with the report, and classifies each lemma by
what the result MEANS rather than by the raw prover verdict — the same solved
trace is a counterexample to an `all-traces` safety property and a witness for
an `exists-trace` executability one:

- `property_verified`: an `all-traces` safety property was proved;
- `counterexample`: an `all-traces` safety property was falsified by a trace;
- `witness_found`: an `exists-trace` executability or attack witness exists;
- `no_witness`: an `exists-trace` property was conclusively falsified;
- `incomplete`, `undetermined`, `unfinishable`, `invalidated`, `error`: the
  audit established nothing.

The process exits `0` when every selected lemma holds, `2` when a selected
lemma is falsified, `3` for an otherwise inconclusive audit, and `1` for a run
that failed outright. `--prove` / `--lemma` narrow the audit exactly as they
narrow the prover; a lemma outside the filter is absent from the report rather
than reported as inconclusive. Each theory also gets a JSON trace file (named
in its `trace_file` field) so a reported counterexample has a trace to point
at; an explicit `--output-json` overrides the derived path.

The mode mirrors the `--state-audit` of our Haskell fork so the two binaries
emit the same schema and the same exit codes;
`scripts/zksec_report_gate.sh` runs both over the same theories and compares.
Object-key ORDER is not part of that schema — aeson does not preserve the
written order and `serde_json` sorts — so compare the two through a JSON
reader (`jq -S`), never byte-for-byte.

## Partial-proof diagnostics

`--proof-diagnostics` is the other ZKSec-branch report mode. It checks the
proof text a theory already carries WITHOUT handing its `sorry` nodes to the
autoprover, and reports every proof state left open:

```sh
tamarin-rs --proof-diagnostics=proof-diagnostics.json --lemma=my_partial_lemma model.spthy
```

For each explicit `sorry`, unreplayable step, or lemma with no proof at all it
records the lemma and proof-tree path, the stored step that failed (when there
was one), the current guarded formulas and open goals, the proof methods that
apply at that exact state, and the whole constraint system. The console prints
all of that but the constraint system; the report file carries everything.

The process exits `0` for a complete checked proof and `4` when proof states
remain — deliberately neither of the audit's `2`/`3`, so a CI job can tell
"this proof is unfinished" from "this property is false" by exit code alone.

Select with `--lemma`, not `--prove`: `--prove` hands the very `sorry` nodes
this mode reports to the autoprover, so the combination is refused — as is
`--proof-diagnostics` with `--state-audit`, since the two answer opposite
questions. Both refusals carry the Haskell fork's message and exit 1.

`scripts/zksec_report_gate.sh` gates this mode against the Haskell fork too.

## Per-lemma proof budget

`--lemma-timeout=SECONDS` is a ZKSec-branch addition with no counterpart in
upstream Tamarin or in our Haskell fork — neither has a per-lemma wall-clock
budget. It gives each targeted lemma at most that much proof search; a lemma
still running when its budget expires is cut short, reported
`analysis incomplete`, and **the run continues with the next lemma**:

```sh
tamarin-rs --prove --lemma-timeout=30 model.spthy
```

Without it, one non-converging lemma blocks the whole file and every other
result in it is lost — you learn nothing about the lemmas that would have
finished. That is the failure mode the flag exists to remove, and it is the
difference between "this model has a problem somewhere" and "these four
lemmas are fine, this one does not converge".

Notes:

- **Absent, it changes nothing.** No budget is installed and the search runs
  unbounded, which is the HS-faithful default. A cut only ever happens because
  you asked for one.
- **A cut is never a verdict.** The lemma reports `analysis incomplete`, so an
  overrunning lemma cannot be mistaken for a proved or a falsified one. Under
  `--state-audit` it lands in the `incomplete` bucket and the process exits
  `3`, which already means "inconclusive" there — distinguishable from the `2`
  that means "this property is false".
- **The budget is per lemma, not per run.** A lemma's position in the file does
  not eat into its budget.
- **It bounds proof search, not theory loading.** A theory that is slow to
  close is unaffected; the budget starts when the lemma's search does.
- `=0` is a budget of zero seconds — already spent when the search starts, so
  every targeted lemma comes back `analysis incomplete`. That is the
  deterministic way to exercise the path (`tests/lemma_timeout.rs` uses it);
  omit the flag to run unbounded.
- It composes with `--bound=N`, which cuts by proof DEPTH rather than by wall
  clock. Depth is reproducible but hard to choose; a time budget is the one you
  want when the question is "is this lemma going to finish at all?".

## Ablations without duplicate files

An ablation -- running a theory as if one transition or assumption did not
exist -- otherwise costs a near-duplicate copy of the whole file, which drifts
from its original the moment either is edited.

```sh
tamarin-rs --without-restriction=SomeAssumption --prove theory.spthy
tamarin-rs --without-rule=SomeTransition       --prove theory.spthy
```

Both drop the named item after parsing and before elaboration, are `=`-only,
`global`, and repeatable. A theory using neither is byte-identical to before.

**A name that matches nothing is a hard error, not a silent no-op.** An
ablation that quietly removed nothing would report the *unablated* verdict
under a command line claiming to have ablated, and the reader would draw the
opposite conclusion from the one the evidence supports.

One caution about ablations generally: removing an assumption always falsifies
the property that rested on it. That is arithmetic, not a finding. An ablation
is evidence only when the assumption it removes is independently justified --
otherwise the counterexample is just the flag you passed.

## Interactive proof sessions (`session`)

`tamarin-rs session` keeps one closed theory and proof tree alive in a detached
Unix-socket daemon so an agent or script can step hard, stalling proofs
interactively without reloading the theory on every command:

```sh
tamarin-rs session start model.spthy --lemma=my_lemma
tamarin-rs session frontier --limit=20
tamarin-rs session show n0
tamarin-rs session methods --frontier --match='!KU( ~k )' --first --json
tamarin-rs session submit n0:0
tamarin-rs session submit-auto --frontier -p 'St_1(' -p '!KU( ~k )' --max-steps=64 --timeout=15
tamarin-rs session auto --frontier --timeout=10
tamarin-rs session checkpoint before_split
tamarin-rs session rollback before_split
tamarin-rs session export -o=model_proof.spthy
tamarin-rs session stop
```

Key properties:

- **Stable, monotonic node IDs (`n0`, `n1`, ...)** across `submit`,
  `submit-auto`, `auto`, `reset`, and `rollback`; evicted or rolled-back IDs
  are never reused.
- **Fixed-string filtering and caps:** `--match` on `frontier` and `methods`
  matches fixed substrings by default (pass `--regex` for regular expressions),
  with `--first` and `--limit=N` to keep wide-frontier output concise.
- **Parallel batch stepping:** `submit n1:0 n2:1` (or `submit --stdin` piped
  from `methods --frontier --first --json | jq -r '.rows[] | "\(.node):\(.idx)"'`)
  computes independent proof steps in parallel via Rayon and pooled Maude, then
  commits sequentially with optimistic validation.
- **Pattern-guided macro steps (`submit-auto`):** repeatedly applies a
  prioritized list of `-p` method matchers across target subtrees in parallel,
  stops early if the lemma is decided, and stops cleanly on leaves where no
  pattern matches (pass `--only-closed` to discard partial expansions).
- **Bounded autoprove grafting (`auto`):** splits its total `--timeout` across
  targets, stops early when the lemma becomes decided, honors global
  `-b`/`--bound` as `--depth`, and discards timed-out incomplete runs unless
  `--depth` or `--keep-partial` is passed. All grafted nodes keep their
  constraint systems (`SysRetention::KeepAll`) so partially closed subtrees
  stay inspectable and steppable.
- **Replayable export:** `export -o=proof.spthy` writes the full closed theory
  (preserving untouched lemmas' stored proofs) for independent replay under
  `tamarin-prover`.

## License

All contributions are considered MIT-licensed by default. However, code derived
from Tamarin is GPL 3.0 and the upstream submodule and patches
are also GPL 3.0. As such, **the built binary is GPL 3.0.** See the
[licensing notes](docs/LICENSING.md) for details.
