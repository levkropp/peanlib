import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_mul_eq_succ_d20988c7 : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (a : Int), a ≠ 0 → I p (a * Int.ofNat p) = I p a + 1 := by
  intro p hp a h
  change V p (a * Int.ofNat p).natAbs = V p a.natAbs + 1
  rw [absMul]
  change V p (a.natAbs*p) = V p a.natAbs + 1
  rw [Nat.mul_comm a.natAbs p]
  exact Peanlib.Structural.original p a.natAbs (Peanlib.MathlibView.lower p hp.out) (absNonzero h)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_mul_eq_succ_d20988c7
