# Nat.tendsto_primeCounting: full eventual-threshold semantic equivalence (no exact credit)

Pinned Mathlib, official stock Lean. The actual native Filter.Tendsto atTop atTop proposition is equivalent in both directions to the full threshold property via generic filter characterization. In PA, use beta-coded explicit prime tally B(n,x) as count of primes strictly below n. The exact first-order formula is ∀k∃N∀n∀x, (N≤n → B(n+1,x) → k≤x). Both directions are checked by the stock kernel on the exact original declaration type with the original proof excluded through opaque dependencies.

The PA proof uses complete constructive count surjectivity to obtain N with B(N,k), then monotonicity gives the eventual bound, inclusive n+1 being handled by order transitivity. The bundled count graph is total. All six standalone exports and both coded projections have zero axioms. Native Filter and the semantic equivalence retain disclosed propext/Classical.choice/Quot.sound. No exact coverage credit.

Run verify-stock.ps1 -MathlibWorkspace <pinned Mathlib workspace> in an independent folder.
