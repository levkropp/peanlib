# Normalized exact subtraction-graph comparisons

This independently packaged supplement contains only the subtraction graph
ports whose raw Mathlib source types have axiom-bearing spelling dependencies,
but whose theorem has an axiom-free definitionally equal normalized spelling.

Every evidence directory has its pinned task, checked proof, independent stock
Lean Replay, arithmetic companion, and independently audited graph support
module. FinExact.lean saves the normalized theorem. It directly applies the PA
Replay.arithmetic export; no original source theorem proof is referenced.

CheckFinExact.lean is freshly checked after module compilation. It independently
collects and prints all axiom dependencies of constants used by the original
source type (these are kept separately; no exclusions). It audits the saved
normalized theorem's axioms as empty, confirms its proof directly references
Replay.arithmetic and not the source theorem, asks Lean Kernel.isDefEq to
compare the original type with the clean theorem type, and uses Kernel.check
on a typed let assigning the clean theorem at the unmodified source type.
These are the same definitional conversion and typed assignment checks as the
canonical source comparison for normalized signatures.

The ledger fragment records the raw source type axiom dependencies, exact
normalized type spelling, saved theorem's empty dependency list, and explicit
kernel_defeq_typed_let fresh-check kind. The raw type dependencies are *not*
claimed as empty; the normalized proof is axiom-free and type-equivalent.

To independently reproduce each published record, clear LEAN_PATH and
LEAN_SRC_PATH and compile Replay.lean to Replay.olean and SubgraphSupport.lean
to SubgraphSupport.olean. Set LEAN_PATH to the record directory and compile
Arithmetic.lean into Arithmetic.olean, then append pinned Mathlib dependency
paths and compile FinExact.lean into FinExact.olean. Finally run
CheckFinExact.lean. The source type dependency array and the zero-axiom report
for the saved normalized theorem must match the ledger record. The exact raw
type assignment is an actual kernel check, not a pretty-printed type match.

normalize.mjs is the regeneration script for the isolated subtraction discovery
workspace (.work/fin-subgraph4) including private independently verified
worker receipts that failed the stricter raw-type named-theorem axiom report.
It reuses the existing immutable PA tasks and their audited compiled artifacts;
the packaged records themselves are directly independently reproducible
without relying on those artifacts. package.mjs stages only successfully
normalized records, never the ordinary raw-type cohort.
