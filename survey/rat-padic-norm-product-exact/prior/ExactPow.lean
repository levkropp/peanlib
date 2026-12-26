import PowSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem powExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (q : Rat) {k : Nat}, Int.ofNat (V p (Int.pow q.num k).natAbs) - Int.ofNat (V p (Nat.pow q.den k)) = Int.ofNat k * R p q := by
  intro p hp q k
  have h := (Peanlib.MathlibView.primeIff p).mpr hp.out
  have h1 : V p (Nat.pow q.num.natAbs k) = k * V p q.num.natAbs := Peanlib.Structural.original p q.num.natAbs k h
  have h2 : V p (Nat.pow q.den k) = k * V p q.den := Peanlib.Structural.original p q.den k h
  rw [absPow,h1,h2]
  exact mulSub k (V p q.num.natAbs) (V p q.den)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.powExact
