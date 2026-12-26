import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_of_int_f3e41f9b : ∀ {p : Nat} {z : Int}, R p (rint z) = Int.ofNat (I p z) := by
  intro p z
  change Int.ofNat (I p z) - Int.ofNat (V p 1) = Int.ofNat (I p z)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact intOfNatSubZero _
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_of_int_f3e41f9b
