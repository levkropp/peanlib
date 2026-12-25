# Original-type dependency audit and normalized exact-import upgrades

This is a metadata/evidence repair, not new proof credit. The 78 affected
source declarations appeared among the 286 supplementary exact matches at
commit 362077116cce0752d5eaaf81d8a114f7af1c2695. The pinned Lean audit of
all 286 actual original Mathlib theorem types found 83 source types with
axiom-bearing spelling: five already declared normalized, 78 missing this
classification. The existing PA task/proof/replay receipts and saved exact
comparison sources and hashes are unchanged.

ReadSourceTypes.lean independently audits each original source theorem type
by collecting all axiom dependencies of constants in that type. The JSON
contains each source and actual dependencies, plus the 78 affected records.

The upgraded fresh checks use the existing independently compiled clean
host theorem. They establish that its proof (or a same-module proof it uses)
reaches the exact pinned PA export, does not reference the source theorem
as a proof, and has zero axiom dependencies. They independently collect the
original type dependencies, check they match the audited list, ask Lean
Kernel.isDefEq to compare original and clean types and Kernel.check to
check a typed let assigning the saved theorem at the unmodified source type.
Each per-source report is exactly the fresh dependency JSON line and saved
theorem zero-axiom output line. When a group shares a host proof module, one
fresh Lean process independently imports it and checks the group; the
individual reports preserve its exact ordered pairs of output lines.

## Reproduce

Use the original pinned Mathlib checkout and Lean 4.33.1. The original
comparison paths and PA receipt paths remain in each replacement record.
No binary compiled objects are included; all builds go into a private
.work directory. From the repository root set PEANIS_ROOT, MATHLIB_ROOT,
and MATHLIB_WORKSPACE as needed, then run:

    node survey/supplemental-normalized-upgrade/audit-source-types.mjs
    node survey/supplemental-normalized-upgrade/upgrade-pnat.mjs all 4
    node survey/supplemental-normalized-upgrade/upgrade-int.mjs

The PNat worker compiles immutable Replay and Arithmetic with stock Lean;
it checks their full recorded zero-axiom logs, compiles shared GraphHost,
Bridge and ArithmeticBridge once where needed, and compiles the existing
ScopeExact host under pinned Mathlib. The Int worker compiles the original
two aggregate replay and host paths once and verifies their source bytes
against the published commit. Both independently run the new fresh import.
They stage only successful replacements and proof/report source artifacts.

To integrate a repair, replace only the matching existing source ledger
entries with replacements.json; do not append new source names or change
the exact numerator. Keep the older fresh-import file paths as history.
The normal scope audit checks the new report hashes and exact contents.
