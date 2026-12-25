# Landmark 1: Irrationality of the square root of 2

**Verified semantic equivalence only; not an exact-source proof port. Counts toward exact coverage: false.** Original pinned Mathlib theorem is irrational_sqrt_two in Mathlib.NumberTheory.Real.Irrational:

    Irrational (Real.sqrt (2 : ℝ))

The full coded PA theorem is:

    ∀ k : Nat, k*k ≠ 2

The earlier general Mathlib bridge irrational_sqrt_ofNat_iff specialized at n=2 gives the complete source proposition iff not IsSquare (2:Nat). IsSquare unfolds to existence of a natural r with 2=r*r, hence precisely the quantified nonsquare statement (equality orientation reversed). Raw-to-coded applies this bridge to the assumed actual irrationality proposition and rules out every natural square witness. Coded-to-raw uses the forall nonsquare PA proposition to reject the IsSquare witness and applies the reverse direction of the same bridge. Neither direction invokes irrational_sqrt_two itself; fresh transitive source-proof exclusion passed.

The self-contained PA proof is direct ordinary arithmetic: k=0 or 1 gives a square of 0 or 1; otherwise k≥2, so 4≤k*k by multiplication monotonicity, contradicting k*k=2. This is the complete PA formula, not merely a floor-square-root graph or a specialization restricting k. All six standalone stock Lean replay declarations and coded target projection have zero axioms.

The actual raw source type, both host semantic directions, and closed semantic equivalence depend on propext, Classical.choice, Quot.sound. These dependencies are disclosed and separately checked, never counted as an axiom-free exact real-source proof. Run verify-stock.ps1 with the pinned Mathlib workspace to reproduce the stock replay, raw source type audit, host equivalence, and fresh kernel typed assignment with source-proof absence.
