# Peanis v0.0.3 combined stock research candidate

Exact local commit 0635186e36a48abecdb8b6631ecef31db10b353a,
parent 5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0.
Branch refs/heads/v0.0.3-combined-source-research.
The minimal Git bundle requires the parent; fetch it into a separate clone:

    git fetch peanis-v003-combined.bundle refs/heads/v0.0.3-combined-source-research:refs/heads/v0.0.3-combined-source-research
    git checkout v0.0.3-combined-source-research
    git rev-parse HEAD

Bundle and patch contain source only. Full tested candidate binary SHA
7bc634f792818d12f9f467aff698426604991b28a45e4521a8fd1728518e8678.
Official stock Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Old v0.0.2 checkout remains unchanged. No external push.

Full stock validation:
- lake build: 117/117 jobs, Tests.Self 336 raw trials, 46 receipts, 127 rules.
- lake env lean Audit.lean: 1108 project theorems no axioms, 127 rule projections.
- node mcp/test.mjs: 72 requests including pinned replay.
- interface/pages generated files --check.
- python scripts/combined-regression.py: six fail-closed negatives; exact
  report and emitted source identity plus separately fresh official stock
  replay for induction/library and unsupported ACA/estimate legacy fallback.
- Added universal Tests.Combined.linkedExact/standaloneExact rfl lemmas.
  Standard Lean axioms only in this meta-level source-equality dependency
  closure; actual PA receipt theorem axioms are zero.
- Actual sample-combined.json with supplied sample task/proof exhibits full
  unchanged original verify-checked report plus emittedSource string.
  Its independently compiled archived standalone SHA
  fa5267a5b0384bd7b2b923601e35550c10ed2d36905cbde1730129f83d17c153.
  See docs/combined-cli.md for required independent replay and receipt pin.

Benchmark:
- exact earlier paired observations small/medium/large in first-results.json.
- Final v0.0.3 ABBA balanced four whole receipt runs in results.json:
  original v0.0.2 separate linked verification + emit vs v0.0.3 combined,
  then independent fresh stock Lean compilation in each run.
- Real 81875-byte odd-square certificate, exact task/proof and output source
  hashes in each row. Every source identical to archived standalone source,
  every linked output/report identical, all six no-axiom audit lines exact,
  fresh compilation with unchanged Replay.lean and pinned task/proof bytes
  unchanged before/after. No replay artifact or verification bypass.
- Linked+emit median wall 13.729s -> 10.765s (21.6%); CPU 13.597s -> 10.744s
  (21.0%). Whole receipt median wall 29.210s -> 26.904s (7.90%),
  CPU 32.269s -> 30.627s (5.09%). CPU counts actual subprocess including child
  stock Lean. Source proof fixture generation is not measured; both official
  checks and fresh output comparison are.
- Exact benchmark harness bench.py normally lives in
  peanis-combined-research/.work/combined-benchmark/. It uses sibling
  peanis-stock-candidate and peanlib-fast-tools/.work receipt directories, and
  official toolchain path. ABBA command:
      python .work/combined-benchmark/bench.py odd-square-checked odd-square-checked
  No RNG; ABBA fixed. Old and candidate pins explicit. First pair command
  labels quad-projection-checked quad-scalar-checked odd-square-checked.
  Scheduler and I/O varied with separate pinned HOL proof prerequisite build.
- Next downstream adoption must explicitly recognize actual candidate
  revision and preserve old 5ec2bb3e... receipt provenance. No production pin
  changes in this packet.
