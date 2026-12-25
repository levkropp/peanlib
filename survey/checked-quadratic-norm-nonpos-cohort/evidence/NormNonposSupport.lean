import QuadSupport
namespace Peanlib.CheckedQuadNorm
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
def rawNorm (d x y:Code) : Code := rawAdd (rawMul x x) (rawNeg (rawMul (rawMul d y) y))
def magNorm (k a b:Nat) : Nat := a*a+k*(b*b)
def NormCert : Prop := ∀ k a b:Nat,
  Eqv (rawNorm (rawNeg (natCode k)) (natCode a) (natCode b)) (natCode (magNorm k a b)) ∧
  Eqv (rawNorm (rawNeg (natCode k)) (natCode a) (rawNeg (natCode b))) (natCode (magNorm k a b)) ∧
  Eqv (rawNorm (rawNeg (natCode k)) (rawNeg (natCode a)) (natCode b)) (natCode (magNorm k a b)) ∧
  Eqv (rawNorm (rawNeg (natCode k)) (rawNeg (natCode a)) (rawNeg (natCode b))) (natCode (magNorm k a b))
theorem dNeg {d:Int} (hd:d≤0) : d = -Int.ofNat d.natAbs := by
  cases d with
  | ofNat d => cases d with
    | zero => rfl
    | succ d => change (Int.negSucc d).NonNeg at hd; cases hd
  | negSucc d => rfl
theorem normValueCF (H:NormCert) (d:Int) (hd:d≤0) (x y:Int) :
    x*x-d*y*y=Int.ofNat (magNorm d.natAbs x.natAbs y.natAbs) := by
  have D : decode (rawNeg (natCode d.natAbs)) = d :=
    (neg_correct _ (natCode_correct _)).trans (dNeg hd).symm
  have h : decode (rawNorm (rawNeg (natCode d.natAbs)) (encode x) (encode y)) = x*x-d*y*y :=
    add_correct _ _ (mul_correct _ _ (decode_encode x) (decode_encode x))
      (neg_correct _ (mul_correct _ _ (mul_correct _ _ D (decode_encode y)) (decode_encode y)))
  have E : Eqv (rawNorm (rawNeg (natCode d.natAbs)) (encode x) (encode y))
      (natCode (magNorm d.natAbs x.natAbs y.natAbs)) := by
    cases x with
    | ofNat a => cases y with
      | ofNat b => exact (H d.natAbs a b).1
      | negSucc b => exact (H d.natAbs a b.succ).2.1
    | negSucc a => cases y with
      | ofNat b => exact (H d.natAbs a.succ b).2.2.1
      | negSucc b => exact (H d.natAbs a.succ b.succ).2.2.2
  exact h.symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct _))
theorem magZero {x:Int} (h:x.natAbs=0) : x=0 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc n => cases h
theorem magPositive {x:Int} (h:x<0) : 0<x.natAbs := by
  cases x with
  | ofNat n => change (Int.negSucc n).NonNeg at h; cases h
  | negSucc n => exact Nat.zero_lt_succ _
def absClean (x:Int) : Int := if x≤-x then -x else x
theorem absNat (n:Nat) : absClean (Int.ofNat n)=Int.ofNat n := by
  cases n with
  | zero => rfl
  | succ n =>
    have H : ¬Int.ofNat n.succ ≤ -Int.ofNat n.succ := by
      intro bad
      cases bad
    exact if_neg H
theorem natLeIntZero {n:Nat} (h:0≤n) : 0≤Int.ofNat n := by
  have hn : 0+0≤0+n := by rw [Nat.zero_add 0, Nat.zero_add n]; exact h
  have H := (Peanlib.CheckedQuad.Difference.le 0 0 n 0).mpr hn
  rw [Peanlib.CheckedQuad.Difference.pos,Peanlib.CheckedQuad.Difference.pos] at H
  exact H

theorem strictNegNonpos {d:Int} (h:d<0) : d≤0 := by
  cases d with
  | ofNat n => change (Int.negSucc n).NonNeg at h; cases h
  | negSucc n =>
    have H := (Peanlib.CheckedQuad.Difference.le 0 (n+1) 0 0).mpr (Nat.zero_le ((n+1)+0))
    rw [Peanlib.CheckedQuad.Difference.neg,Peanlib.CheckedQuad.Difference.pos] at H
    exact H
end Peanlib.CheckedQuadNorm
#print axioms Peanlib.CheckedQuadNorm.natLeIntZero
#print axioms Peanlib.CheckedQuadNorm.strictNegNonpos
#print axioms Peanlib.CheckedQuadNorm.normValueCF
#print axioms Peanlib.CheckedQuadNorm.magZero
#print axioms Peanlib.CheckedQuadNorm.magPositive
#print axioms Peanlib.CheckedQuadNorm.absNat
#print axioms Int.le_of_lt
#print axioms Int.ofNat_le
#print axioms Int.ofNat.inj
