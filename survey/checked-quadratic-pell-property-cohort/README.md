# Checked quadratic pell-property cohort

4 unique full Mathlib theorem types, independently exact stock Lean 4.33.1; normalized types only where raw type carries actual dependency metadata.

Standalone checked PA pin `5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0`, six zero-axiom declarations, negative export used directly. Signed pair (positive,negative) equality is sum-cross equality. Native host decodes signed arithmetic, independently proves all helper operations, and checks each original type via kernel defeq plus fresh raw declaration or typed let. No Mathlib theorem reused as proof; exact host and fresh logs included.

Rebuild Replay.lean standalone with empty LEAN_PATH and LEAN_SRC_PATH, then QuadDifference, QuadSigned, QuadSemantic, QuadSupport, PellSupport, PellPropertySupport and each QuadPort with pinned Mathlib path plus cohort directory only. Check each QuadFresh in a separate Lean process. Do not mix legacy or other Replay module names.

Proof generation uses signed-coordinate polynomial ring proofs; machine-independent generator source available. `Pell.Solution₁` is fully kernel-definitionally equal to the clean concrete subtype `Sol d`, with explicit conjunction of coordinate product and reverse product with conjugation both equal one. Sol and its projection helpers are axiom-free. Seven checked PA formulas prove all four coordinate products with conjugate, norm equation rearrangements under the actual norm-one equality, and magnitude square calculation. These imply the full original norm-one/unitary iff and three full Pell solution property theorems via clean explicit subtype semantics and signed interpretation. Candidate proof 9,594 bytes, 23.513s. No source theorem reused.
