import ZPowSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem zpowExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (q : Rat) {k : Int}, R p (rzpow q k) = k * R p q := by
  intro p hp q k
  have h := (Peanlib.MathlibView.primeIff p).mpr hp.out
  cases k with
  | ofNat n =>
    exact powExact q
  | negSucc n =>
    change R p (rinv (rpow q (n+1)))=Int.negSucc n*R p q
    rw [invPrime p h]
    have hn : R p (rpow q (n+1)) = Int.ofNat (n+1)*R p q := powExact q
    rw [hn]
    exact negSuccMul n (R p q)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.zpowExact
