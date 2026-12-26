import Replay
import ScaleView
import NNRatDivisionSupport
namespace Peanlib.AbundancyRatExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.AbundancyScaleExact
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatNormalizeBridge Peanlib.RatOrderBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem productCert : ProductCert := by
  intro a b c d g h p q s t Cac Cbd Gad Gbc hg hh e1 e2 e3 e4
  have R : Nat.Coprime (p*q) (s*t) ∧ g*h=Nat.gcd (a*b) (c*d) := by
    apply Decidable.byContradiction
    intro deny
    apply Replay.exportedNegative
    intro product rest
    have v := product a b c d g h p q s t
      ((nCoprimeIff _ _).mpr (coprimeFromGraph Cac)) ((nCoprimeIff _ _).mpr (coprimeFromGraph Cbd))
      ((nGcdIff _ _ _).mpr (gcdFromGraph Gad)) ((nGcdIff _ _ _).mpr (gcdFromGraph Gbc))
      ((nLtIff _ _).mpr hg) ((nLtIff _ _).mpr hh) e1 e2 e3 e4
    exact deny ((nAndIff (nCoprimeIff _ _) (nGcdIff _ _ _)).mp v)
  exact ⟨reducedRealize _ _ R.1,R.2.symm ▸ gcdGraph (a*b) (c*d)⟩
def index (n:Nat) : Rat := rdiv productCert (rnat (divisorPlainSum n)) (rnat n)
theorem indexNorm (n : Nat) : index n = normNat (divisorPlainSum n) n := by
  unfold index rnat
  rw [rdivInt]
  rfl
theorem normIpos (s n : Nat) : ipos (normNat s n).num=(normNat s n).num.natAbs := (congrArg ipos (normNumerator s n)).symm
theorem normIneg (s n : Nat) : ineg (normNat s n).num=0 := (congrArg ineg (normNumerator s n)).symm
theorem twoCrossLt (s n : Nat) : rlt (rnat 2) (normNat s n) ↔ 2*(normNat s n).den < (normNat s n).num.natAbs := by
  apply (ratLtCross _ _).trans
  unfold crossLeft crossRight
  rw [normIpos,normIneg]
  change (2*(normNat s n).den + 0*1 < 0*(normNat s n).den + (normNat s n).num.natAbs*1) ↔ _
  rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one]
theorem normCrossLe (s m t n : Nat) : rle (normNat s m) (normNat t n) ↔ (normNat s m).num.natAbs*(normNat t n).den ≤ (normNat t n).num.natAbs*(normNat s m).den := by
  apply (ratLeCross _ _).trans
  unfold crossLeft crossRight
  rw [normIpos,normIpos,normIneg,normIneg,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
theorem abSum (n:Nat) : cleanA n ↔ 2*n<divisorPlainSum n := by
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro product rest
  apply rest
  intro scale rest
  apply rest
  intro self rest
  apply rest
  intro sumLaw rest
  exact deny ((nBiIff (nLtIff _ _) (nLtIff _ _)).mp (sumLaw n (properPlainSum n) (divisorPlainSum n) (divisorPlainSumProperAdd self n)))
theorem ratioTwo (s n : Nat) (hn:n≠0) : 2*n<s ↔ 2*(normNat s n).den<(normNat s n).num.natAbs := by
  have H := nnDivScale s n hn
  change 0<Nat.gcd s n ∧ Nat.gcd s n*(normNat s n).num.natAbs=s ∧ Nat.gcd s n*(normNat s n).den=n at H
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro product rest
  apply rest
  intro scale rest
  apply rest
  intro self rest
  apply rest
  intro sumLaw rest
  apply rest
  intro twoLaw leLaw
  exact deny ((nBiIff (nLtIff _ _) (nLtIff _ _)).mp (twoLaw (normNat s n).num.natAbs (normNat s n).den (Nat.gcd s n) s n ((nLtIff _ _).mpr H.1) H.2.1 H.2.2))
theorem abundantIffIndex : ∀ {n:Nat}, cleanA n ↔ rlt (rnat 2) (index n) := by
  intro n
  rw [indexNorm]
  by_cases hn:n=0
  · subst n
    constructor
    · intro h; exact False.elim (Nat.not_lt_zero _ h)
    · intro h
      have e : false=true := h
      exact False.elim (Bool.noConfusion e)
  · exact (abSum n).trans ((ratioTwo (divisorPlainSum n) n hn).trans (twoCrossLt _ _).symm)
theorem totalScaledBound (n m q:Nat) (e:n=m*q) (hq:0<q) : divisorPlainSum m*q≤divisorPlainSum n := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro product rest
  apply rest
  intro scale rest
  apply rest
  intro self rest
  apply scale
  intro app rest
  apply rest
  intro bound rest
  apply rest
  intro order rest
  apply rest
  intro mono growth
  have H := scaledProperBound app bound order mono n m q e hq
  apply deny
  rw [divisorPlainSumProperAdd self m,divisorPlainSumProperAdd self n,cleanAddMul,←e]
  exact Nat.add_le_add_right H n
theorem indexMonotone : ∀ {n m:Nat}, n≠0 → m∣n → rle (index m) (index n) := by
  intro n m hn hd
  obtain ⟨q,e⟩ := hd
  have hq : 0<q := Nat.zero_lt_of_ne_zero (fun z=>hn (e.trans (z.symm ▸ Nat.mul_zero m)))
  have hm : m≠0 := fun z=>hn (e.trans (z.symm ▸ Nat.zero_mul q))
  rw [indexNorm,indexNorm]
  apply (normCrossLe _ _ _ _).mpr
  let S := divisorPlainSum m
  let T := divisorPlainSum n
  have H := nnDivScale S m hm
  have K := nnDivScale T n hn
  change 0<Nat.gcd S m ∧ Nat.gcd S m*(normNat S m).num.natAbs=S ∧ Nat.gcd S m*(normNat S m).den=m at H
  change 0<Nat.gcd T n ∧ Nat.gcd T n*(normNat T n).num.natAbs=T ∧ Nat.gcd T n*(normNat T n).den=n at K
  apply (nLeIff _ _).mp
  intro deny
  apply Replay.exportedNegative
  intro product rest
  apply rest
  intro scale rest
  apply rest
  intro self rest
  apply rest
  intro sumLaw rest
  apply rest
  intro twoLaw leLaw
  exact leLaw (normNat S m).num.natAbs (normNat S m).den (normNat T n).num.natAbs (normNat T n).den (Nat.gcd S m) (Nat.gcd T n) S T m n q ((nLtIff _ _).mpr H.1) ((nLtIff _ _).mpr K.1) H.2.1 H.2.2 K.2.1 K.2.2 e ((nLeIff _ _).mpr (totalScaledBound n m q e hq)) deny
end Peanlib.AbundancyRatExact
#print axioms Peanlib.AbundancyRatExact.productCert
#print axioms Peanlib.AbundancyRatExact.index
#print axioms Peanlib.AbundancyRatExact.indexNorm
#print axioms Peanlib.AbundancyRatExact.twoCrossLt
#print axioms Peanlib.AbundancyRatExact.normCrossLe
#print axioms Peanlib.AbundancyRatExact.abundantIffIndex
#print axioms Peanlib.AbundancyRatExact.indexMonotone
