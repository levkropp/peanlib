import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_zero_le_padicValRat_of_nat_afbc6a42 : ∀ {p : Nat} (n : Nat), (0 : Int) ≤ R p (rnat n) := by
  intro p n
  change (0 : Int) ≤ Int.ofNat (V p n) - Int.ofNat (V p 1)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h, intOfNatSubZero]
  exact Int.natCast_nonneg _
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_zero_le_padicValRat_of_nat_afbc6a42
