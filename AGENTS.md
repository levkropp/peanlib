# Peanlib proof agent

Work from the repository root using Node.js 22+ and Lean 4.33.1. Every Peanlib proof requires both a PA certificate and a standalone Lean replay with Peanis v0.0.1 at `eeb77c79c5cb80abfa709301af9cc02f0c346081`. Set `PEANIS_ROOT` to a clean, built checkout or use a sibling `../peanis`. Read `peanis reference` in that checkout for the primitive language. No npm packages or Mathlib imports are needed for PA.

## Solve an immutable task

1. Preserve `["pa",goal,"?"]`. Copy it and edit only index 2. Do not change a pin, the checker or an audit to admit a proof. Stop if the requested theory is ACA₀. A first-order goal alone does not turn an ACA₀ derivation into a PA certificate. Any conservation run belongs in Peanis and needs an independently pinned PA output.
2. Start `node mcp/server.mjs` once over stdio. Use `peanlib_search`, `peanlib_lemma`, `peanlib_predicate` and `peanlib_specialize` to construct a proof. Number terms are integers 0 through 255, `["v",i]`, `["s",x]`, `["+",x,y]`, `["*",x,y]` or `["pair",x,y]`. Use decimal digits for nonnegative safe integers. The nearest binder has number index zero. Each introduced binder shifts free variables by one.
3. Send `{task,proofs}` to `peanlib_trials`. Each proof is a candidate for field 2, not a whole submission. Inspect each trial, even when the overall operation is successful. Follow issue paths from the linked request root. Insert `"?"` to expose a goal and its context. Trials share no hypotheses. Library linking inserts a `["library",rows,body]` wrapper if needed. Built-in names stay for Peanis to expand.
4. Send `{task,draft}` to `peanlib_link` for the portable linked submission or to `peanlib_verify` for actual kernel verification. `peanlib_emit` also returns the standalone source. On the CLI use `node peanlib.mjs verify TASK DRAFT NEW_DIRECTORY`. Keep task, submission, evidence and source. Require `ok`, `kernel`, `standalone`, input and output `pa`, and zero axioms for all listed declarations. Replay with `lean NEW_DIRECTORY/Replay.lean`. Read the `ordinaryExportPremise` field. The unconditional result is the negative translation. Do not infer a constructive witness from a classical existence proof.

## Rewrite with a proved equivalence

Use `peanlib_rewrite` with `{task,steps}`. Each step names a Peanlib lemma and has `path` and optional `terms`. Specialize all outer number binders to expose a top-level `iff`. Start each path at the current formula, with `[]` for the root. Use child indices 1 and 2 for `imp`, `and` and `iff` or 1 for `not`, `all` and `ex`. Terms refer to number slots at the selected occurrence. The side must match syntactically. Up to 32 ordered steps, 64 edges per path, depth 512 and 300,000 expanded nodes per checked tree are allowed.

A preview has `kernel:false` and one open `obligation`. Retain the original task. Add `proof` for the obligation to the same call. An explicit `"?"` is an incomplete proof. With `artifacts:"draft"` a successful call includes the original task with index 2 filled. Use `"full"` for the linked submission and standalone Lean source too. Pass `{task,draft}` to `peanlib_module` to use the result in Lean. Run `node peanlib.mjs rewrite examples/rewrite.task.json examples/rewrite.plan.json Result` to reproduce the example locally.

## Linear arithmetic

Try `peanlib_linear` on a pinned task with outer `all` binders, then `imp` premises made of ordinary natural comparisons. The conclusion can be a comparison or `"bot"`. Use `le`, `lt`, `=`, `s`, `+` and multiplication by constants. Request `artifacts: "draft"` to reuse the proof field or `artifacts: "full"` for the draft, linked proof and Lean source. The default summary still requires Lean verification and standalone replay. The CLI equivalent is `node peanlib.mjs linear TASK NEW_DIRECTORY`. See [the tree balance problem](examples/linear.task.json). A limit, unsupported input or unsuccessful elimination leaves the theorem open. Preserve the original task and continue with ordinary proof steps.

## Ordinary arithmetic in Lean

Check `arithmetic` in a successful result. When present, the kernel has checked the exact encoding, the equivalence to the negative interpretation and an unconditional ordinary theorem. The directory contains `Arithmetic.lean` and `arithmetic.json`. MCP `peanlib_emit` or `peanlib_linear` with full artifacts supplies `arithmeticSource` alongside the independent `source`. Recheck the companion by compiling `Replay.lean` to `Replay.olean` and setting `LEAN_PATH` to its directory. A value of `null` is normal for unsupported syntax. Never erase the premise of `Replay.exported`. For bounded existentials put the guard first, as in the [bounded example](examples/bounded.task.json). The bound may use outer variables only. For one-variable equations, one side must be independent of the quantified variable.

## Import or deliver a Lean module

Use `node peanlib.mjs module NEW_DIRECTORY NAME ...`, optionally with `--draft TASK DRAFT` or `--linear TASK`. For MCP use `peanlib_module` with `names` and an optional `task` and `draft` pair or `linearTask`. Each eligible component exposes `.arithmetic` and its two supporting theorems. Require `kernel` and `importChecked`, PA input and output, and an empty `axioms` array. Standalone modules include the released definitions. Use `--peanis` only for a project that already imports the pinned checker. Check `Peanlib.Checked.ID.paProof`, `.paSound` and `.exportedNegative`. Read the ordinary premise in `components`. Exact ports have the additional unconditional `.original` and the two-way `.equivalent` proof. A proof written in Lean using these constants still needs its own Peanis certificate to qualify as a PA proof.

## Add to the library

Use `tools/calculus.mjs` to register ordinary proof steps and import the generator in `tools/proofs.mjs`. Register dependencies before their consumers. Every exported lemma, including helpers, needs its own task, submission, replay and evidence. Initialize a new task with `node tools/tasks.mjs init ID` before proof search. Existing pins are read-only. Try `node tools/trial.mjs ID`, then `node tools/tasks.mjs build ID`, `node tools/verify.mjs --refresh ID`, `node tools/library.mjs build` (automatically regenerates the combined source coverage, README and browser data after the library audit). Run `node tools/progress.mjs --write` after a standalone comparison-ledger change. Run `node tools/test.mjs` before handing off. The generator, catalog and browser do not establish acceptance.

## Private replay artifact handoff for new batch workers

A freshly verified receipt can opt into retaining its already audited stock
Lean objects in memory: Replay alone for graph-only certificates, or Replay
and Arithmetic when a checked arithmetic sidecar exists. Call
`worker.verify(task, draft, {retainArtifacts: true})`, then
`saveResult(result, privateReceiptDirectory)` as usual and
`installReplayArtifacts(result, privateReceiptDirectory)` (from
`tools/prover.mjs`). A false return means no fresh handoff is available;
run the normal independent Replay/Arithmetic compilation instead. A source,
receipt or Lean-identity mismatch throws; do not silently reuse any object.
The helper only accepts the original in-process result once and writes only
into a real private `.work` receipt directory. A resumed worker must compile
normally. Do not publish compiled objects or change the separate exact host
module compilation and fresh-import audit. The public CLI/MCP default is
unchanged. Reproduce the handoff regression with
`node tests/replay-retention.mjs`; add `--replay-only` for a graph-only receipt, or `--mathlib` for a pinned Mathlib exact
type and fresh import benchmark.

## Supplementary exact source-type release gate

The actual Mathlib theorem type may depend on axiom-bearing spelling
constants even if a separately saved, definitionally equal PA-derived
theorem is axiom-free. Before publishing a new supplementary exact cohort,
run the pinned Mathlib source-type audit (separate from the PA and exact
kernel checks):

    node survey/supplemental-type-dependencies.mjs --require-explicit --names-file survey/NEW_COHORT/entries.json

The names file can contain source-name strings, source records, or an
entries array. Positional theorem names select individual sources. The
default ledger is sources/scope-evidence.json (a verified sharded storage
manifest). Core tools use the lossless logical ledger reader; choose another
pinned monolithic export with --ledger PATH for a staged check. See
survey/SCOPE-LEDGER-STORAGE.md for compatibility export and append rules. Without selection, the audit checks
all supplementary exact names. Set MATHLIB_ROOT and MATHLIB_WORKSPACE as
usual, or pass --lean-path in the pinned built environment.

The explicit rollout flag requires both `mathlibTypeAxioms` (entry) and
`exact_import.source_type_axioms` to match the actual audited dependency
list, including explicit empty arrays for dependency-free raw types. Any
nonempty list must use normalized typed-let fresh evidence. Legacy direct
records without explicit arrays may be checked without the rollout flag;
only the actual pinned audit establishes that an omitted list is clean.
The diagnostic writes its generated Lean source, raw audit log and result
under .work, never modifies the proof or source ledger, and fails on any
missing or mismatched metadata. It does not confer exact credit: keep the
independent PA replay, zero-axiom saved proof, type conversion and fresh
kernel assignment checks.


## Reuse a recorded exact source certificate

`peanlib_search` also discovers supplementary source matches and
`kind: "supplementary"` lists these separately from canonical lemmas. A
supplementary awaiting-match receipt is marked open, not exact. The ordinary
`lemma` and `specialize` interfaces still operate on registered canonical
Peanlib lemmas only.

For either a canonical or supplementary **already verified exact** source
name, retrieve its audited portable PA certificate with:

    node peanlib.mjs source-certificate Nat.div2_val
    node peanlib.mjs source-certificate Nat.div2_val NEW_DIRECTORY

The second command writes unchanged task.json, linked proof.json,
Replay.lean, evidence.json and a separate source-match.json manifest into a
new directory. `peanlib_source_certificate` is the read-only MCP equivalent;
choose `artifacts: "full"` to obtain exact artifact text bytes instead of
just paths and hashes. A pending or unproved source is rejected. The lookup
audits the selected immutable PA receipt and recorded source-match evidence,
but does not run a new Lean kernel or source-import check. Source-match
metadata keeps original type dependencies separate from saved theorem axioms.

For a fresh PA-only reusable module from that receipt, use:

    node peanlib.mjs module NEW_DIRECTORY --source-certificate Nat.div2_val

or pass `sourceName` to `peanlib_module`. It independently rechecks the exact
linked PA submission, requires the task/proof/replay hashes to stay unchanged,
and checks a fresh module import. Use `Peanlib.Checked.submission` and its
exported PA theorems. This never registers a canonical lemma automatically
and does not include the separately archived exact Mathlib host alias; do
not combine `sourceName` or `--source-certificate` with a Mathlib view, draft
or linear task. Reproduce the exact host evidence using the source-match
artifact paths and cohort instructions if you need the original Mathlib
spelling.

### Optional batch audit of supplementary exact receipts

The batch command does not change the coverage ledger, register new lemmas,
or infer a source-type proof from a matching PA task. It requires an explicit
selection and mode:

    node tools/audit-source-certificates.mjs --mode source-host-records --cohort scope-proofs --limit 10
    node tools/audit-source-certificates.mjs --mode pa-replay --name Nat.div2_zero --name Int.natAbs_surjective --jobs 2

Repeat `--name` for exact source names or `--cohort` for directories under
`survey/` (matching recorded evidence paths). These selectors are mutually
exclusive. `--all` requires an explicit `--limit`. Use the report's
`selection.nextOffset` and its `scopeLedgerSHA256` to page over an unchanged
ledger; named sources may also be rerun separately. Parallel replay workers
default to one and are capped at eight.

The `source-host-records` mode checks current pinned host artifacts, paths,
hashes, normalization metadata, and archived PA receipt audit, but does not
run a new Mathlib import or Lean kernel check. `pa-replay` additionally invokes
the pinned Peanis checker/kernel and independently compiles stock Lean replay
for each unique actual task/proof/replay lineage. Identical bytes can serve
multiple separately audited source aliases; each archived host proof and
artifact location remains explicit. Fresh PA checks do not freshly validate
the source theorem's type conversion or Mathlib import. Reproduce those using
their separate cohort host build instructions. Pending matches and unknown
names fail, and no mode creates coverage credit.

The diagnostic writes one JSON report to stdout; exit 1 means an audited source
or PA replay failed and exit 2 means an invalid invocation or unstable ledger.
Reports are diagnostics, not reusable trust tokens. There is no persistent
success cache. Run `node tests/source-certificate-audit.mjs` for the record
regression or add `--replay` for a bounded actual fresh PA replay test.

## Exact Mathlib aliases

For canonical exact library matches, use `node peanlib.mjs module NEW_DIRECTORY --mathlib NAME ...` when you need Mathlib-compatible constants. Supplementary source certificates and their archived exact host proofs are handled separately as above. Set `MATHLIB_ROOT` and, for a dependency, `MATHLIB_WORKSPACE`. Use `--lean-path` only in an existing pinned environment. MCP accepts `mathlib` set to `lake` or `lean-path`. Use the returned `exact.name` from `peanlib_mathlib` in `import AsMathlib`. The separate module `Peanlib` continues to work alone.

Record `mathlibTypeAxioms` for the source spelling, `exact.axioms` for the saved theorem and `exact.premises` for any additional logical assumptions. A source type dependency can disappear by definitional reduction or by changing proof fields in an instance. Check the normalized theorem for zero axioms. The kernel must verify conversion, assignment at the unmodified type and a fresh import. Never filter names out of an axiom report. See `survey/PrimeView.lean.inc` and run `node tests/mathlib.mjs` with the pinned environment.

## Pinned PA translations

Check `node peanlib.mjs mathlib NAME` for a proposed translation, any `counterpart` and `mathlibTypeAxioms`. To prove just the arithmetic translation, add the source name and lemma ID to `sources/counterparts.json`, pin with `node survey/targets.mjs --pin`, then follow the normal immutable task workflow. These PA proofs leave the exact comparison open. Do not register the same theorem in both ledgers. To promote a result, preserve its pin, move the pair to `sources/ports.json` and finish the comparison.

Run `node survey/type-dependencies.mjs` with the pinned Mathlib to recheck axiom dependencies of constants appearing in the **types**. Use `--write` only to record a deliberate inventory update. A type dependency is distinct from the axiom audit of an independent PA replay. Never weaken the audit to include additional ports.

## Mathlib comparisons

The survey is a work queue. `peanlib_mathlib` returns proposed targets for recognized signatures. Before proving a port, add its unique source and ID to `sources/ports.json` and use `node survey/targets.mjs --pin` to copy the goal from the pinned inventory. Do not label a proposal as a translation theorem. Add both directions of the correspondence in stock Lean. During development run `node survey/compare.mjs --only NAME` for the new result. Add `--pure` if only stock Lean is available. A selected check never updates the ledger. For coverage run `node survey/compare.mjs --write` with a pinned Mathlib checkout. Set `PEANLIB_JOBS` between 1 and 16 to bound the workers. The kernel must accept the PA-derived result at the original elaborated type. The module hashes and the combined proof source must agree across worker counts. When a correspondence needs a supporting theorem, use its verified PA export. Record the dependency in `survey/bridges.mjs` so that the selection, the module and the comparison all check it. Read `needs` and inspect any `auxiliary` entries. Avoid all axioms, proof holes, native decision oracles and references to the results being ported. Keep the survey, Lean comparisons and the PA acceptance path separate. Never increase credit by narrowing a filter or ignoring unknown files.

Only the owner publishes this repository.

For formally composed PA evidence, a conditional terminal receipt is not the unconditional result. Preserve and validate every canonical component, exact syntax-level antecedent DAG, shared PA prelude, linked declaration blocks, and actual stock zero-axiom formal derivation/target-binding audit. Use `component_index_path` and the formal derivation report hash, and export the full composition. Never count a host-only implication as an unconditional PA proof.
