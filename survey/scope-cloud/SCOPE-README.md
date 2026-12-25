# Peanlib evidence-aware Mathlib inventory — first cloud pass

**Pinned Mathlib:** `0df444a360eaa60ab8c11dca51a86af692955474`
**Peanis comparison ledger pin:** `eeb77c79c5cb80abfa709301af9cc02f0c346081`

## Results

The cloud independently verified the SHA-256 of all 32 catalog chunks and the Git blob SHA-1 of all 8,311 indexed Mathlib files against the actual pinned source checkout. It emitted 257,452 rows: 202,058 confirmed theorem declarations, six unresolved catalog theorem slots, and 55,388 other declarations. 232,839 rows have conservative source-header extracts. The six out-of-range locations are reported rather than suppressed (all are generated names attributed to Tactic/ToDual).

The existing theorem progress count remains 626 exact PA ports (recorded comparison/replay ledger; no replays performed by the cloud). It also records four recognized open targets, four Nat grammar-gap theorems with freshly checked axiom-free local Lean bridges awaiting PA certificate links, 576 remaining Nat syntax gaps, 200,848 other outside-direct-grammar theorem slots, and six unresolved source slots.

There is no exact known denominator for PA-provable Mathlib statements. The existing 626/202,064 = 0.30980% is a conservative all-source-theorem-slot coverage figure, not a proof that everything in that denominator is PA-expressible. Recognized target implementation is 626/630 = 99.365%. These are distinct measures.

## Read the data

- `slots.ndjson.gz`: the complete catalog overlay, one JSON row per source slot. Each row records source identity, syntax and proof status, research lane, source evidence and tags; reviewed targets additionally include source-specific encoding obligations. Exact ledger evidence is bound by task, bridge and replay hashes.
- `summary.json`: reconciled counts, nonexclusive surface markers, per-lane counts, source-location anomalies and caveats.
- `reviews.json`: 19 manually investigated source rows, including concrete number/finite-data coding plans, generic polymorphism distinctions, four locally verified bridges and the separately audited RH equivalence.
- `review-targets.csv`: explicitly reviewed/proposed targets and four pre-existing hard pinned open targets, ranked by near-term tractability; work still needs PA pin/certification.
- `review-packets.csv`: per-file review packets, prioritized by proof-engineering family. These are triage groups, not proved expressibility.
- `scope_index.py`, `scope_priorities.py`, `test_scope_index.py`: standard-library-only, reproducible source indexing and output reconciliation.
- `scope_reviews.json`: editable source review ledger.

The full test checked every row and 626 exact-port receipts, 19 manual reviews, and the RH/div2 distinctions. It does not replace Lean verification or the existing Peanis checker.

## Research workflow

1. Use the local Lean footprint extractor to gather elaborated type domain heads and constant symbols; ingest it with `--footprints`. For Prop-valued definitions, provide the body footprint as a separate field. This improves prioritization but does not establish an interpretation.
2. For each surface/footprint review candidate choose a **representation of each quantified domain**, a closed first-order statement or a clearly scoped schema, and state the assumptions required. A finite specialization of a polymorphic theorem is not an exact theorem port.
3. Pin the exact arithmetic formula and prove its interpretation in Lean. Record the axiom audit separately. In particular, `RiemannHypothesis` is a Prop definition, not a theorem slot; the local host equivalence to the Mertens growth criterion was rechecked with propext, Classical.choice and Quot.sound, not a choice-free bridge or an RH PA proof.
4. Check a PA certificate and standalone replay, then exact source type match, before incrementing exact-PA coverage. Keep pending/candidate, external semantic equivalence, narrower specializations, ACA0 results and PA replays distinct.
5. Work first on div2 and small reusable arithmetic-graph families (bit operations, least factors, binomial and power bounds), then signed/rational and finite-coded common structures. The four recognized-but-unproved targets include Bertrand, Dirichlet primes in progressions and primes congruent to one. Syntactic recognition does **not** imply quick solvability.

## Reproduce

From the archive root, with the original Peanlib snapshot and the exact pinned Mathlib source checkout:

```sh
python3 -B scope_index.py \
  --catalog /path/to/peanlib \
  --mathlib /path/to/mathlib4 \
  --review scope_reviews.json \
  --output scope-results
python3 -B scope_priorities.py scope-results
python3 -B test_scope_index.py scope-results
```

Optional footprint NDJSON (plain or gzip), via `--footprints path`, uses rows of `[module, [[name, kind, [domainHeads, constants], optionalDefBodyFootprint], ...]]`; identifiers are Lean name strings. The module names use Mathlib dot syntax. No proof terms are read by the source indexer.

## Interpretation limits

The lanes are deliberately research routes, not semantic classification or an exact PA-provability denominator. They are assigned by source module/name, lexical header markers, and optional elaborated symbol footprints. A source header can omit section variables, include overloaded notation or contain a proposition whose meaning is not apparent without elaboration. The all-slots inventory therefore enables systematic auditing, not a claim of completed mathematical classification. Source code comes from the pinned public Mathlib checkout; the private local proof/equivalence records were supplied by the coordinating work.
