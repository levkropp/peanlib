import IntervalRatNNRatCoreSupport
import IntervalRatNNRatOrderSupport
import IntervalRatGraphSupport
import Lean.Util.CollectAxioms

set_option linter.deprecated false
set_option linter.auxLemma false
namespace Peanlib.RatNormalizeBridge
open Peanlib.IntervalRatCompare Peanlib.RatCoreBridge Peanlib.RatOrderBridge

theorem gcdPos (n d : Nat) (hd : d≠0) : 0<Nat.gcd n d := by
  apply Nat.pos_of_ne_zero
  intro e
  obtain ⟨q,h⟩ := (gcdGreatest n d).2.1
  exact hd (h.trans ((congrArg (· * q) e).trans (Nat.zero_mul q)))

theorem quotPos (g d : Nat) (h : g ∣ d) (hd : d≠0) : 0<d/g := by
  apply Nat.pos_of_ne_zero
  intro e
  exact hd ((mulQuot h).symm.trans ((congrArg (g * ·) e).trans (Nat.mul_zero g)))

theorem mulDvdScale (g a b : Nat) (h : a ∣ b) : g*a ∣ g*b := by
  obtain ⟨q,e⟩ := h
  exact ⟨q,(congrArg (g * ·) e).trans (mulAssoc _ _ _).symm⟩

theorem gcdQuotCoprime (n d : Nat) (hd : d≠0) :
    Nat.Coprime (n / Nat.gcd n d) (d / Nat.gcd n d) := by
  let g := Nat.gcd n d
  let a := n/g
  let b := d/g
  let c := Nat.gcd a b
  have hg : 0<g := gcdPos n d hd
  have h1 : g*a=n := mulQuot (gcdGreatest n d).1
  have h2 : g*b=d := mulQuot (gcdGreatest n d).2.1
  have v1 : g*c ∣ n := h1 ▸ mulDvdScale g c a (gcdGreatest a b).1
  have v2 : g*c ∣ d := h2 ▸ mulDvdScale g c b (gcdGreatest a b).2.1
  have h3 : g*c ∣ g := (gcdGreatest n d).2.2 (g*c) v1 v2
  have h4 : c ∣ 1 := cancelDvd hg (Eq.mpr (congrArg (fun z => g*c ∣ z) (Nat.mul_one g)) h3)
  exact dvdEqual h4 ⟨c,(Nat.one_mul _).symm⟩

def normNat (n d : Nat) : Rat :=
  if hd : d=0 then rzero
  else if hg : Nat.gcd n d=1 then ⟨Int.ofNat n,d,hd,hg⟩
  else ⟨Int.ofNat (n/Nat.gcd n d),d/Nat.gcd n d,
    fun e => Nat.not_lt_zero _ (e ▸ quotPos _ _ (gcdGreatest n d).2.1 hd),
    gcdQuotCoprime n d hd⟩

theorem normNumerator (n d : Nat) :
    Int.ofNat (normNat n d).num.natAbs = (normNat n d).num := by
  unfold normNat
  split
  · rfl
  · split <;> rfl

theorem normNonneg (n d : Nat) : rle rzero (normNat n d) := by
  apply (ratLeCross rzero (normNat n d)).mpr
  have h := (normNumerator n d).symm
  have e : ineg (normNat n d).num=0 := congrArg ineg h
  unfold crossLeft crossRight
  rw [e]
  change 0 * (normNat n d).den + 0*1 ≤ 0*(normNat n d).den + ipos (normNat n d).num*1
  rw [Nat.zero_mul]
  exact Nat.zero_le _

def nnDivNat (n d : Nat) : NNQ := ⟨normNat n d,normNonneg n d⟩

theorem nnDivScale (n d : Nat) (hd : d≠0) :
    0<Nat.gcd n d ∧
    Nat.gcd n d * nnnum (nnDivNat n d)=n ∧
    Nat.gcd n d * nnden (nnDivNat n d)=d := by
  refine ⟨gcdPos n d hd,?_⟩
  change Nat.gcd n d * (normNat n d).num.natAbs=n ∧ Nat.gcd n d * (normNat n d).den=d
  unfold normNat
  rw [dif_neg hd]
  split
  · rename_i h
    change Nat.gcd n d*n=n ∧ Nat.gcd n d*d=d
    rw [h]; exact ⟨Nat.one_mul _,Nat.one_mul _⟩
  · exact ⟨mulQuot (gcdGreatest n d).1,mulQuot (gcdGreatest n d).2.1⟩

theorem nnDivZero (n : Nat) : nnDivNat n 0=nnzero := by
  apply Subtype.ext
  change normNat n 0=rzero
  unfold normNat
  rw [dif_pos rfl]

end Peanlib.RatNormalizeBridge
#print axioms Peanlib.RatNormalizeBridge.normNat
#print axioms Peanlib.RatNormalizeBridge.nnDivNat


