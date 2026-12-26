import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_one_78514493 : ∀ {p : Nat}, R p (rint 1) = 0 := by
  intro p
  change Int.ofNat (V p 1) - Int.ofNat (V p 1) = 0
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  rfl
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_one_78514493
