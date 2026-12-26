# Catalog v2 proposal — review only

No active catalogue, proof ledger, exact numerator, or denominator was changed by this isolated proposal. The pinned Mathlib revision and Lean 4.33.1 are unchanged.

## Proposed admission policy

Version 1 remains an immutable historical source inventory (202,058 identified theorem names + 6 unresolved names; 202,064 possible theorem slots; 55,388 other declaration rows). The repair retains every v1 row, source location, classifier, target hash and exact proof identity.

The recommended extended v2 policy is consistent with the historical inventory's **named source slot** interpretation. The original inventory already contains at least 371 explicitly located alias declarations, 50 generated additive/dual translations, and 33 other generated-origin references. It must not burn these historical counts or silently treat alias multiplicity as additional mathematical results.

We admit only names satisfying all of the following:

1. An actual pinned elaborated Lean theorem constant in its exact owning Mathlib module.
2. No prior slot with that exact full name anywhere in the complete v1 catalogue.
3. Independent own-module source-location evidence with exact definition range in the source index references, corroborated by the stock server declaration-range extension. Direct, alias and generated categories are tagged independently.
4. A pinned scanner signature and its actual existing arithmetic/Nat/outside type classification, never inferred from theorem spelling.
5. For generated translations, the source range is an exact to_additive or to_dual attribute token and the origin is an existing compiler theorem constant. This is a separately generated source declaration/type, not proof credit for the originating theorem and not a second independent mathematical result merely because it has another name.

Private named theorem declarations are distinguished, not hidden; v1 already includes them. Only explicitly located declarations in the selected categories are admitted. Other generated helpers, automation-generated equation theorems, simps results, internal constants or absent references are not assumed eligible by this repair. We do not assert that v2 exhausts every actual Mathlib theorem constant, mathematical claim, or PA-expressible statement.

| Policy | Additional named rows | Indexed theorem slots incl. 6 unresolved | 5% exact target |
|---|---:|---:|---:|
| Historical v1 | 0 | 202,064 | 10,104 |
| v2 direct handwritten only | 379 | 202,443 | 10,123 |
| v2 handwritten + explicit aliases | 5,176 | 207,240 | 10,362 |
| v2 extended (recommended) | 19,603 | 221,667 | 11,084 |

Extended additions: 379 directly written exact source identifiers (8 arithmetic, 3 Nat, 368 outside), 4,797 exact explicit alias identifiers (10 arithmetic, 15 Nat, 4,772 outside), and 14,427 exact translated declarations (11,963 additive and 2,464 dual; scanner outside). These are 19,603 distinct newly indexed names, 1,800 affected source files, and no removed historical row. The separate proof numerator still counts deduplicated **full source names with accepted exact PA evidence**, not bare declarations, aliases, origin proofs, formula rewrites, scope candidates or semantic-only equivalences. The number of distinct formulas and standalone PA evidence objects remains a distinct statistic.

## Verification and reproducibility

The independent stock Lean range audit manually imports the exact pinned Mathlib environment with private/server data enabled, checks actual theorem kind and owning module, calls both Lean.findDeclarationRanges? and the server declaration range extension, and matches line/UTF-16 column for every admission. All 19,603 passed, including all 379 handwritten, all 4,797 explicit aliases, and all 14,427 generated translation names. Range results and summary retain the actual output and digest; verified names/metadata are emitted by the builder in sources/catalog-v2-admissions.json. The original suffix-match diagnostic and exact handwritten/alias categories are retained in the separate omission-review artifact. All categories are source-index admissions, never PA theorem-credit evidence.

From a clean release checkout and the same pinned stock compiler-produced .work/declarations.ndjson:

    python audit-v1-policy.py PINNED_MATHLIB BASELINE_ROOT V1_POLICY_REPORT.json
    python audit-generated-translations.py PINNED_MATHLIB BASELINE_ROOT/.work/declarations.ndjson GENERATED_REPORT.json
    python ../ilean-reference-omissions-review/audit.py BASELINE_ROOT/.work/declarations.ndjson PINNED_MATHLIB BASELINE_ROOT OMITTED_REFERENCE_REPORT.json
    node build-proposal.mjs BASELINE_ROOT BASELINE_ROOT/.work/declarations.ndjson OMITTED_REFERENCE_REPORT.json GENERATED_REPORT.json ISOLATED_OUTPUT extended
    python check-range-audit.py ISOLATED_OUTPUT/sources/catalog-v2-admissions.json range-results.json.gz --input RANGE_INPUT.json
    lean --run RangeAudit.lean RANGE_INPUT.json RANGE_RESULTS.json
    python check-range-audit.py ISOLATED_OUTPUT/sources/catalog-v2-admissions.json RANGE_RESULTS.json --summary RANGE_SUMMARY.json

Use the pinned Mathlib LEAN_PATH and stock Lean 4.33.1.

The builder rejects an output path inside the baseline checkout, every collision with an indexed name, missing or mismatched actual compiler theorem signature, mutation of any historical row or target hash, and mismatch of the scan digest. The three migration reports include per-file and per-classification deltas, previous and proposed manifest digest, exact proof ledger snapshot, and target counts. The snapshot numerator is informational because the selected release may advance before applying the migration. No proof ledger is written by the builder. Actual complete proposed catalogue trees are in the isolated build directories; reproduce them from the reviewed scripts instead of committing copies of every variant.

The extended proposal passes the unmodified source catalogue loader and an actual stock Lean type-dependency audit of all 648 recognized target types (147 have type axiom dependencies, 501 do not). The generated scope index reconciles all 8,311 source files and 277,055 slots (277,049 elaborated footprints + 6 unresolved). The 18 added arithmetic targets retain their scanner-derived formula and task hash but remain unproved unless independently admitted by the exact proof gate.

## Migration after root v1 release

1. Archive/tag the final v1 published commit, manifest and source counts; preserve the historical exact snapshot separately. Never overwrite a historical denominator in place, and never splice percentages across version boundaries. Select the approved v2 policy and run the builder against the latest clean v1 release and pinned compiler scan. Stage new catalogue chunks, sources/mathlib.json, sources/catalog-v2-admissions.json, sources/catalog-history/v1-mathlib.json and translated target file. The proposed migration source patch adds a version-aware scanner, strict catalogue validator that reconstructs v1 chunk hashes by removing only frozen admissions, generated version labels, and version-aware invariant tests; it does not change the allocator or proof checker.
2. Run node survey/run.mjs --reuse-scan against staged v2 with the same verified compiler scan; run node survey/targets.mjs --screen, then node survey/type-dependencies.mjs --write with pinned Mathlib and stock Lean. Every newly recognized formula is a new candidate, not an accepted PA proof. Keep sources/comparisons.json, sources/ports.json, sources/scope-evidence.json, sources/semantic-evidence.json, existing tasks/replays/evidence unchanged through this migration.
3. Rebuild research scope data from the same full pinned environment footprint NDJSON:

    python -B survey/scope-cloud/scope_index.py --catalog . --mathlib PINNED_MATHLIB --review survey/scope-cloud/scope_reviews.json --footprints .work/scope-footprints.ndjson --output .work/scope-v2
    python -B survey/scope-cloud/scope_priorities.py .work/scope-v2
    python -B survey/scope-cloud/test_scope_index.py .work/scope-v2
    python -B survey/scope-cloud/build_explorer.py . .work/scope-v2
    python -B survey/scope-cloud/build_site.py .work/scope-v2 docs/scope-data.js
    node tools/progress.mjs --write
    node tools/test.mjs --quick
    node survey/supplemental-type-dependencies.mjs --check

All source explorer chunks and metadata must remain exactly aligned to the v2 catalogue by full index, including warm initial shard, per-file/source/lane totals, generated README, header, arithmetic and landmark data. Validate generated catalogue version, chosen policy, historical slots, admission count, current numerator and ceil(total/20) against approved denominator. Synthetic v1 arithmetic tests remain historical fixtures. The source explorer basis includes current catalogue version and historical denominator, with a plain note that this is a named declaration-slot lower bound, not PA-provability denominator or tally of independent proofs.

4. Verify the migrated release's exact proof numerator equals the final v1 release numerator before new credits. Admission of an omitted source name is not proof admission: rerun the actual stock PA certificate standalone and the exact source-type fresh import (including raw axiom closure and opaque-inclusive source-proof exclusion) for every previously unindexed proof. Only then append that full source name once via the ordinary exact-proof merge gate. The archived Rotate omissions and other separately sourced proof candidates remain noncredit until this step succeeds. Do not reconstruct or reclassify old proof artifacts.
5. Publish versioned catalogue migration as an explicit commit after the v1 release, then publish new exact proof admissions as a separate auditable cohort. Confirm GitHub Pages header/explorer uses the same denominator, version, coverage fraction, 5% goal, and evidence-linked total. Do not promise an exhaustive census or PA-provability denominator; report future omissions in separate versioned review.
