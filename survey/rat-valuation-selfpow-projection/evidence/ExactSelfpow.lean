import SelfPowSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem selfpowExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (r : Nat), R p (rinv (ppow p r)) = -(Int.ofNat r) := by
  intro p hp r
  have hPrime := (Peanlib.MathlibView.primeIff p).mpr hp.out
  have h0 : V p 1 = 0 := Peanlib.Structural.original p 0 hPrime
  have hr : V p (Nat.pow p r)=r := Peanlib.Structural.original p r hPrime
  have hp' : 0<p := Nat.lt_trans (Nat.succ_pos 0) hPrime.1
  have hn : ¬ (ppow p r).num < 0 := intNatNotNeg (Nat.pow p r)
  have hpos : 0 < (ppow p r).num := intPosOfNat (powPos p r hp')
  unfold rinv
  rw [dif_neg hn,dif_pos hpos]
  change Int.ofNat (V p (Nat.pow 1 r))-Int.ofNat (V p (Nat.pow p r)) = -(Int.ofNat r)
  rw [onePow,h0,hr]
  exact zeroSub r
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.selfpowExact
