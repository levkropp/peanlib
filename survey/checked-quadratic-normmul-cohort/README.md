# Checked quadratic normmul cohort

1 unique full Mathlib theorem types, independently exact stock Lean 4.33.1; normalized types only where raw type carries actual dependency metadata.

Standalone checked PA pin `5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0`, six zero-axiom declarations, negative export used directly. Signed pair (positive,negative) equality is sum-cross equality. Native host decodes signed arithmetic, independently proves all helper operations, and checks each original type via kernel defeq plus fresh raw declaration or typed let. No Mathlib theorem reused as proof; exact host and fresh logs included.

Rebuild Replay.lean standalone with empty LEAN_PATH and LEAN_SRC_PATH, then QuadDifference, QuadSigned, QuadSemantic, QuadSupport and each QuadPort with pinned Mathlib path plus cohort directory only. Check each QuadFresh in a separate Lean process. Do not mix legacy or other Replay module names.

Proof generation uses signed-coordinate polynomial ring proofs; machine-independent generator source available. The initial generalized signed-pair norm multiplication proof exceeded automation budget. This revised checked PA proof exhausts all 32 sign assignments of five arbitrary integer coordinates. Each branch is a universal polynomial identity for arbitrary nonnegative magnitudes; negative Int constructor magnitudes are instantiated as n+1. The exact original theorem follows by exhaustive constructor elimination, recursive signed-coordinate interpretation, all 32 certified PA branch identities, and a fresh raw original theorem with no axiom dependencies. Candidate verification 117.425 seconds, proof JSON 236,591 bytes.
