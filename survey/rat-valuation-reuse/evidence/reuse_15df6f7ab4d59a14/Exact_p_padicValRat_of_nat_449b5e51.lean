import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_of_nat_449b5e51 : ∀ {p n : Nat}, R p (rnat n) = Int.ofNat (V p n) := by
  intro p n
  change Int.ofNat (V p n) - Int.ofNat (V p 1) = Int.ofNat (V p n)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact intOfNatSubZero _
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_of_nat_449b5e51
