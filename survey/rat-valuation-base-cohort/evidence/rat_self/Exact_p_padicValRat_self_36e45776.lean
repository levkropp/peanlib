import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_self_36e45776 : ∀ {p : Nat}, 1 < p → R p (rnat p) = 1 := by
  intro p hp
  have h := Peanlib.Structural.original p hp
  have h0 : V p p = 1 := h.1
  have h1 : V p 1 = 0 := h.2
  change Int.ofNat (V p p) - Int.ofNat (V p 1) = 1
  rw [h0,h1]
  rfl
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_self_36e45776
