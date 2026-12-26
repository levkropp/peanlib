# Checked quadratic is-pell cohort

3 unique full Mathlib theorem types, independently exact stock Lean 4.33.1; normalized types only where raw type carries actual dependency metadata.

Standalone checked PA pin `5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0`, six zero-axiom declarations, negative export used directly. Five checked signed polynomial formulas directly prove real and imaginary components of both products with conjugates, and norm equality under star. These yield full general concrete IsPell predicate norm, unitary membership and star equivalences for arbitrary signed radicand.

Rebuild Replay.lean standalone with empty LEAN_PATH and LEAN_SRC_PATH, then QuadDifference, QuadSigned, QuadSemantic, QuadSupport and IsPellSupport, then GroupedPort with pinned Mathlib path plus cohort directory only, and GroupedFreshRaw and GroupedFreshNormalized in separate fresh stock Lean processes. Individual original Port and Fresh artifacts are also included for inspection or independent runs. GroupedPort contains all saved theorem declarations and their individual exact comparison blocks; GroupedFreshRaw runs the independent fresh raw original theorem addDecl and collectAxioms check for each source as distinct names. Do not mix legacy or other Replay module names.

PA proof size 6,571 bytes, checked candidate 19.229s. Group CT and fresh processes recorded separately for raw and normalized originals. The actual executed grouped proof and audit sources are the ledger paths; no individual execution of the alternative per-source files is claimed. Machine-readable proof generator included.
