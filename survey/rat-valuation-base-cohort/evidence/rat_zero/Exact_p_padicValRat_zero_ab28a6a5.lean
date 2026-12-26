import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_zero_ab28a6a5 : ∀ {p : Nat}, R p (rint 0) = 0 := by
  intro p
  have h := Peanlib.Structural.original p
  have h0 : V p 0 = 0 := h.1
  have h1 : V p 1 = 0 := h.2
  change Int.ofNat (V p 0) - Int.ofNat (V p 1) = 0
  rw [h0,h1]
  rfl
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_zero_ab28a6a5
