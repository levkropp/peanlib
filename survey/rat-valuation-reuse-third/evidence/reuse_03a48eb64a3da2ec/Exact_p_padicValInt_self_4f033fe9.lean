import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_self_4f033fe9 : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)], I p (Int.ofNat p) = 1 := by
  intro p hp
  exact Peanlib.Structural.original p ((Peanlib.MathlibView.primeIff p).mpr hp.out)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_self_4f033fe9
