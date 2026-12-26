import OrderValSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
open Peanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem orderExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] {n₁ n₂ d₁ d₂ : Int}, n₁≠0 → n₂≠0 → d₁≠0 → d₂≠0 → (R p (divSigned n₁ d₁) ≤ R p (divSigned n₂ d₂) ↔ ∀ n : Nat, Int.pow (Int.ofNat p) n ∣ n₁*d₂ → Int.pow (Int.ofNat p) n ∣ n₂*d₁) := by
  intro p hp a b c d ha hb hc hd
  have hPrime := (Peanlib.MathlibView.primeIff p).mpr hp.out
  have ad : a*d≠0 := by
    intro e
    have e' : a.natAbs*d.natAbs=0 := (absMul a d).symm.trans (congrArg Int.natAbs e)
    exact Nat.not_lt_zero _ (e' ▸ Nat.mul_pos (Nat.pos_of_ne_zero (absNonzero ha)) (Nat.pos_of_ne_zero (absNonzero hd)))
  have bc : b*c≠0 := by
    intro e
    have e' : b.natAbs*c.natAbs=0 := (absMul b c).symm.trans (congrArg Int.natAbs e)
    exact Nat.not_lt_zero _ (e' ▸ Nat.mul_pos (Nat.pos_of_ne_zero (absNonzero hb)) (Nat.pos_of_ne_zero (absNonzero hc)))
  have hAd : V p (a*d).natAbs=V p a.natAbs+V p d.natAbs := (congrArg (V p) (absMul a d)).trans (Peanlib.Structural.original p a.natAbs d.natAbs hPrime (absNonzero ha) (absNonzero hd))
  have hBc : V p (b*c).natAbs=V p b.natAbs+V p c.natAbs := (congrArg (V p) (absMul b c)).trans (Peanlib.Structural.original p b.natAbs c.natAbs hPrime (absNonzero hb) (absNonzero hc))
  rw [divVal p hPrime a c ha hc,divVal p hPrime b d hb hd,natSub,natSub]
  constructor
  · intro h n hn
    have hle := (signedLe _ _ _ _).mp h
    have hle' : V p (a*d).natAbs≤V p (b*c).natAbs := by
      rw [hAd,hBc,Nat.add_comm (V p b.natAbs) (V p c.natAbs)]
      exact hle
    exact (valDvd p n (b*c) hPrime bc).mpr (Nat.le_trans ((valDvd p n (a*d) hPrime ad).mp hn) hle')
  · intro h
    have hle : V p (a*d).natAbs≤V p (b*c).natAbs :=
      (valDvd p _ (b*c) hPrime bc).mp (h _ ((valDvd p _ (a*d) hPrime ad).mpr (Nat.le_refl _)))
    rw [hAd,hBc,Nat.add_comm (V p b.natAbs) (V p c.natAbs)] at hle
    exact (signedLe _ _ _ _).mpr hle
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.orderExact
