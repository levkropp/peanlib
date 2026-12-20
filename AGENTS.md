# Peanlib proof agent

Work from the repository root using Node.js 22+ and Lean 4.33.1. Peanlib is a PA-only client of Peanis v0.0.1 at `eeb77c79c5cb80abfa709301af9cc02f0c346081`. Set `PEANIS_ROOT` to a clean, built checkout or use a sibling `../peanis`. Read `peanis reference` in that checkout for the primitive language. No npm packages or Mathlib imports are needed for PA.

## Solve an immutable task

1. Preserve `["pa",goal,"?"]`. Copy it and edit only index 2. Do not change a pin, the checker or an audit to admit a proof. Stop if the requested theory is ACA₀. A first-order goal alone does not turn an ACA₀ derivation into a PA certificate. Any conservation run belongs in Peanis and needs an independently pinned PA output.
2. Start `node mcp/server.mjs` once over stdio. Use `peanlib_search`, `peanlib_lemma`, `peanlib_predicate` and `peanlib_specialize` to construct a proof. Number terms are integers 0 through 255, `["v",i]`, `["s",x]`, `["+",x,y]`, `["*",x,y]` or `["pair",x,y]`. Use decimal digits for nonnegative safe integers. The nearest binder has number index zero. Each introduced binder shifts free variables by one.
3. Send `{task,proofs}` to `peanlib_trials`. Each proof is a candidate for field 2, not a whole submission. Inspect each trial, even when the overall operation is successful. Follow issue paths from the linked request root. Insert `"?"` to expose a goal and its context. Trials share no hypotheses. Library linking inserts a `["library",rows,body]` wrapper if needed. Built-in names stay for Peanis to expand.
4. Send `{task,draft}` to `peanlib_link` for the portable linked submission or to `peanlib_verify` for actual kernel verification. `peanlib_emit` also returns the standalone source. On the CLI use `node peanlib.mjs verify TASK DRAFT NEW_DIRECTORY`. Keep task, submission, evidence and source. Require `ok`, `kernel`, `standalone`, input and output `pa`, and zero axioms for all listed declarations. Replay with `lean NEW_DIRECTORY/Replay.lean`. Read the `ordinaryExportPremise` field. The unconditional result is the negative translation. Do not infer a constructive witness from a classical existence proof.

## Import or deliver a Lean module

Use `node peanlib.mjs module NEW_DIRECTORY NAME ...`, optionally with `--draft TASK DRAFT`. For MCP use `peanlib_module` with `names` and an optional `task` and `draft` pair. Require `kernel` and `importChecked`, PA input and output, and an empty `axioms` array. Standalone modules include the released definitions. Use `--peanis` only for a project that already imports the pinned checker. Check `Peanlib.Checked.ID.paProof`, `.paSound` and `.exportedNegative`. Read the ordinary premise in `components`. Exact ports have the additional unconditional `.original` and the two-way `.equivalent` proof. A proof written in Lean using these constants still needs its own Peanis certificate to qualify as a PA proof.

## Add to the library

Use `tools/calculus.mjs` to register ordinary proof steps and import the generator in `tools/proofs.mjs`. Register dependencies before their consumers. Every exported lemma, including helpers, needs its own task, submission, replay and evidence. Initialize a new task with `node tools/tasks.mjs init ID` before proof search. Existing pins are read-only. Try `node tools/trial.mjs ID`, then `node tools/tasks.mjs build ID`, `node tools/verify.mjs --refresh ID`, `node tools/library.mjs build` and `node tools/progress.mjs --write`. Run `node tools/test.mjs` before handing off. The generator, catalog and browser do not establish acceptance.

## Mathlib comparisons

The survey is a work queue. `peanlib_mathlib` returns proposed targets for recognized signatures. Before proving a port, add its unique source and ID to `sources/ports.json` and use `node survey/targets.mjs --pin` to copy the goal from the pinned inventory. Do not label a proposal as a translation theorem. Add both directions of the correspondence in stock Lean and run `node survey/compare.mjs --write` with a pinned Mathlib checkout. The kernel must accept the PA-derived result at the original elaborated type. When a correspondence needs a supporting theorem, use its verified PA export. Record the dependency in `survey/bridges.mjs` so that the selection, the module and the comparison all check it. Read `needs` and inspect any `auxiliary` entries. Avoid all axioms, proof holes, native decision oracles and references to the results being ported. Keep the survey, Lean comparisons and the PA acceptance path separate. Never increase credit by narrowing a filter or ignoring unknown files.

Only the owner publishes this repository.
