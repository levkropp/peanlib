# Lucas–Lehmer closed form in Peano arithmetic

One exact pinned Mathlib theorem: `LucasLehmer.X.closed_form`, for every natural modulus `q` and every iteration index. The modulus-zero carrier is the actual integer ring ZMod 0, not a dropped edge case.

The native closed form expresses the Lucas–Lehmer recurrence by the conjugate quadratic powers of 2 + sqrt(3) and 2 − sqrt(3). The arithmetic encoding uses three unbounded natural beta-coded tables. At index i their values are a, b, z; the initial values are (2,1,4), and the recurrence is

* a' = a*a + 3*(b*b)
* b' = 2*(a*b)
* z' + 2 = z*z.

Actual PA induction proves a*a = 1 + 3*(b*b) and z = 2*a throughout every such trace. A separate closed PA theorem proves the existence of the complete triple table at every length (not just a conditional invariant). Natural coordinate associativity and six raw signed-coordinate identities are separate independently replayed PA certificates. The native interpretation uses the already independently checked signed ZMod arithmetic cast lemmas to identify both original conjugate powers simultaneously in all moduli. In particular, it does not invoke the original Mathlib theorem, general ring extensionality, quotient axioms, or a source-level proof of the closed form.

The four canonical PA receipts and checks are listed in `evidence/proof-components.json`. The primary receipt is the full arbitrary trace invariant; the two auxiliary coordinate certificates are actually consumed transitively by the exact native proof; the totality certificate independently documents nonvacuity of the PA graph. Every canonical receipt is stock Lean 4.33.1. The trace and totality use checked candidate pin 0635186e36a48abecdb8b6631ecef31db10b353a; associativity and signed-code equalities used the actual legacy checker eeb77c79c5cb80abfa709301af9cc02f0c346081. The namespaced standalone replay source is identical to the canonical replay apart from explicit namespace replacements, to allow the independent PA environments to coexist. The already published Lucas residue/minimum-factor native dependencies are likewise namespaced. The 25 signed cast support modules reference existing byte-identical public source instead of duplicating them.

`evidence/FreshExact.lean` performs the actual source kernel-defeq comparison, unmodified original typed-let assignment, opaque-inclusive source-proof exclusion, and checks actual transitive PA exports/verification and native cast proof dependencies. The original source type names propext and Quot.sound, while the saved exact theorem and the complete PA/native bridge have no axioms.

To reproduce the PA receipts, place the scripts in `generator/` in a separate `.work/lucas-closed-form157/` directory of a Peanlib checkout, then run the four closed-*.mjs generators with PEANIS_FAST_ROOT_V3 set to the pinned checker build. The build scripts import the existing Peanlib tools. The generated closed-total.mjs is included directly as well as its generator.

To independently compile the exact native source from this packet, use stock Lean 4.33.1 with the pinned Mathlib workspace and the existing Peanis stock library build at eeb77c79c5cb80abfa709301af9cc02f0c346081. In an environment whose LEAN_PATH includes that pinned Mathlib/Peanis build, run the provided build-exact.mjs with an absolute repository path and an empty scratch directory. It verifies referenced signed-cast module hashes, builds module imports in dependency order, compiles the exact theorem and runs the fresh original-type check. All output goes to the scratch directory.
