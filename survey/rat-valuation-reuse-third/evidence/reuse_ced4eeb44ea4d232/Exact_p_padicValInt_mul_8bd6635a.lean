import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_mul_8bd6635a : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] {a b : Int}, a ≠ 0 → b ≠ 0 → I p (a*b) = I p a + I p b := by
  intro p hp a b ha hb
  change V p (a*b).natAbs = V p a.natAbs + V p b.natAbs
  rw [absMul]
  exact Peanlib.Structural.original p a.natAbs b.natAbs ((Peanlib.MathlibView.primeIff p).mpr hp.out) (absNonzero ha) (absNonzero hb)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_mul_8bd6635a
