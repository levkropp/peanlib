# Checked quadratic is-pell-mul cohort

1 unique full Mathlib theorem types, independently exact stock Lean 4.33.1; normalized types only where raw type carries actual dependency metadata.

Standalone checked PA pin `5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0`, six zero-axiom declarations, negative export used directly. Reuses the immutable previously verified v2 norm multiplicativity proof, including all 32 polynomial sign/magnitude cases over arbitrary signed radicand and coordinates. The distinct actual Pell.isPell_mul original follows from qnorm multiplication and the actual two IsPell hypotheses; direct negative PA export in saved proof and fresh original zero axioms. No historical receipt relabeled.

Rebuild Replay.lean standalone with empty LEAN_PATH and LEAN_SRC_PATH, then QuadDifference, QuadSigned, QuadSemantic, QuadSupport and IsPellSupport, then GroupedPort with pinned Mathlib path plus cohort directory only, and GroupedFreshRaw and GroupedFreshNormalized in separate fresh stock Lean processes. Individual original Port and Fresh artifacts are also included for inspection or independent runs. GroupedPort contains all saved theorem declarations and their individual exact comparison blocks; GroupedFreshRaw runs the independent fresh raw original theorem addDecl and collectAxioms check for each source as distinct names. Do not mix legacy or other Replay module names.

Previously verified PA norm multiplication proof 236,591 bytes, v2 original receipt 117.425s; standalone replay independently rerun. Exact group and independent fresh import are new for this source slot. The actual executed grouped proof and audit sources are the ledger paths; no individual execution of the alternative per-source files is claimed. Machine-readable proof generator included.
