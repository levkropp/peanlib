import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_self_1bd30d64 : ∀ {p : Nat}, 1 < p → I p (Int.ofNat p) = 1 := fun {p} h => Peanlib.Structural.original p h
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_self_1bd30d64
