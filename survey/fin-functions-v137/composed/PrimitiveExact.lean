import PrimitiveFormal
import NatPrimeProgressExact
import Mathlib.NumberTheory.PrimesCongruentOne
namespace Peanlib.PrimeProgressExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem progression : ∀ {k : Nat} (n : Nat), k ≠ 0 → ∃ p : Nat, Peanlib.NatPrimeProgressExact.PrimeCF p ∧ n < p ∧ p % k = 1 % k := by
  intro k n hk
  have certificate := PrimitiveFormal.exportedNegative
  exact Peanlib.NatPrimeProgressExact.progression certificate n hk
end Peanlib.PrimeProgressExact
#print axioms Peanlib.PrimeProgressExact.progression
