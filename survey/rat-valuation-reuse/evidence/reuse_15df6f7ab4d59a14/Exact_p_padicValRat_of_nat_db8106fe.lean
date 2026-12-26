import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_of_nat_db8106fe : ∀ {p : Nat} (n : Nat), Int.ofNat (V p n) = R p (rnat n) := by
  intro p n
  change Int.ofNat (V p n) = Int.ofNat (V p n) - Int.ofNat (V p 1)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact (intOfNatSubZero _).symm
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_of_nat_db8106fe
