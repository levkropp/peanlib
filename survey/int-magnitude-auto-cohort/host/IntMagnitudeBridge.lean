import IntDivGraph
import Mathlib.Algebra.Order.Group.Unbundled.Int
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare

/-- Core data-only absolute value, definitional spelling of the Int lattice abs. -/
def iabs (x:Int) : Int := @Max.max Int Int.instMax x (-x)

theorem iabsMagnitude (x:Int) : iabs x = (x.natAbs:Int) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a =>
      change (if Int.ofNat a.succ ≤ -(Int.ofNat a.succ) then -(Int.ofNat a.succ) else Int.ofNat a.succ) = Int.ofNat a.succ
      exact if_neg (fun h => by
        have E : decode (rawNeg (natCode a.succ))= -(Int.ofNat a.succ) := neg_correct _ (natCode_correct _)
        have H:= (le_iff (natCode a.succ) (rawNeg (natCode a.succ))).mpr (by rw [natCode_correct,E];exact h)
        change a.succ+a.succ ≤ 0+0 at H
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.succ_pos _) _) H))
  | negSucc a =>
    change (if Int.negSucc a ≤ -(Int.negSucc a) then -(Int.negSucc a) else Int.negSucc a) = Int.ofNat a.succ
    have H : Int.negSucc a ≤ Int.ofNat a.succ := by
      have e : decode (rawNeg (natCode a.succ))=Int.negSucc a := Peanis.Analysis.Difference.neg a
      have H0 := (le_iff (rawNeg (natCode a.succ)) (natCode a.succ)).mp (Nat.zero_le _)
      rw [e,natCode_correct] at H0
      exact H0
    exact if_pos H

theorem posDecode (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode t)) : x=(t:Int) :=
  sem.symm.trans (((eqv_iff _ _).mp h).trans (natCode_correct t))

theorem negDecode (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (rawNeg (natCode t))) : x= -(t:Int) :=
  sem.symm.trans (((eqv_iff _ _).mp h).trans (neg_correct _ (natCode_correct t)))

theorem magnitudePos (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode t)) : x.natAbs=t :=
  congrArg Int.natAbs (posDecode raw t sem h)
theorem magnitudeNeg (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (rawNeg (natCode t))) : x.natAbs=t := by
  rw [negDecode raw t sem h]
  cases t <;> rfl

theorem absPos (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode t)) : decode (natCode t)=iabs x :=
  (natCode_correct t).trans ((congrArg Int.ofNat (magnitudePos raw t sem h)).symm.trans (iabsMagnitude x).symm)
theorem absNeg (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (rawNeg (natCode t))) : decode (natCode t)=iabs x :=
  (natCode_correct t).trans ((congrArg Int.ofNat (magnitudeNeg raw t sem h)).symm.trans (iabsMagnitude x).symm)

theorem toNatPos (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode t)) : x.toNat=t :=
  congrArg Int.toNat (posDecode raw t sem h)
theorem toNatNeg (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (rawNeg (natCode t))) : x.toNat=0 := by
  rw [negDecode raw t sem h]
  cases t <;> rfl

theorem signZero (raw:Code) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode 0)) : decode (natCode 0)=x.sign := by
  rw [posDecode raw 0 sem h];rfl
theorem signPos (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (natCode t.succ)) : decode (natCode 1)=x.sign := by
  rw [posDecode raw t.succ sem h];rfl
theorem signNeg (raw:Code) (t:Nat) {x:Int} (sem:decode raw=x)
    (h:Eqv raw (rawNeg (natCode t.succ))) : decode (rawNeg (natCode 1))=x.sign := by
  rw [negDecode raw t.succ sem h];rfl

theorem natAddVal {x y a b:Nat} (h:x=a) (k:y=b): x+y=a+b :=
  (congrArg (fun z=>z+y) h).trans (congrArg (fun z=>a+z) k)
theorem natMulVal {x y a b:Nat} (h:x=a) (k:y=b): x*y=a*b :=
  (congrArg (fun z=>z*y) h).trans (congrArg (fun z=>a*z) k)
theorem natSuccVal {x a:Nat} (h:x=a) : x.succ=a.succ := congrArg Nat.succ h
theorem natEqVal (x y:Nat) {a b:Nat} (h:x=a) (k:y=b): a=b ↔ x=y :=
  ⟨fun e=>h.trans (e.trans k.symm),fun e=>h.symm.trans (e.trans k)⟩
theorem natLeVal (x y:Nat) {a b:Nat} (h:x=a) (k:y=b):
    (¬∀ w:Nat,a+w=b→False) ↔ x≤y := by
  refine (negLeIff _ _).trans ?_
  rw [h,k]
theorem natLtVal (x y:Nat) {a b:Nat} (h:x=a) (k:y=b):
    (¬∀ w:Nat,a.succ+w=b→False) ↔ x<y := by
  refine (negLeIff _ _).trans ?_
  rw [h,k]
  exact Iff.rfl
theorem natCastVal (x:Nat) {t:Nat} (h:x=t) : decode (natCode t)=(x:Int) :=
  (natCode_correct _).trans (congrArg Int.ofNat h.symm)
theorem tsubPos (x y:Nat) {a b t:Nat} (hx:x=a) (hy:y=b) (e:b+t=a) :
  x-y=t := by rw [hx,hy];exact (readSub e).symm
theorem tsubNeg (x y:Nat) {a b t:Nat} (hx:x=a) (hy:y=b) (e:a+t=b) :
  x-y=0 := by rw [hx,hy];exact subZero (Nat.le.intro e)

theorem disjBridge {P Q A B : Prop} [Decidable A] (p:P↔A) (q:Q↔B) :
    ((¬P)→Q) ↔ A∨B := by
  constructor
  · intro h
    by_cases ha:A
    · exact Or.inl ha
    · exact Or.inr (q.mp (h (fun pp=>ha (p.mp pp))))
  · intro h no
    cases h with
    | inl ha => exact False.elim (no (p.mpr ha))
    | inr hb => exact q.mpr hb

theorem conjBridge {P Q A B : Prop} [Decidable A] [Decidable B] (p:P↔A) (q:Q↔B) :
    (¬(P→Q→False)) ↔ A∧B := by
  constructor
  · intro h
    exact ⟨Decidable.byContradiction (fun no=>h (fun pp _=>no (p.mp pp))),
      Decidable.byContradiction (fun no=>h (fun _ qq=>no (q.mp qq)))⟩
  · intro h no
    exact no (p.mpr h.1) (q.mpr h.2)

end Peanlib.SignedMagnitude
#print axioms Peanlib.SignedMagnitude.iabsMagnitude
#print axioms Peanlib.SignedMagnitude.posDecode
#print axioms Peanlib.SignedMagnitude.negDecode
#print axioms Peanlib.SignedMagnitude.magnitudePos
#print axioms Peanlib.SignedMagnitude.magnitudeNeg
#print axioms Peanlib.SignedMagnitude.absPos
#print axioms Peanlib.SignedMagnitude.absNeg
#print axioms Peanlib.SignedMagnitude.toNatPos
#print axioms Peanlib.SignedMagnitude.toNatNeg
#print axioms Peanlib.SignedMagnitude.signZero
#print axioms Peanlib.SignedMagnitude.signPos
#print axioms Peanlib.SignedMagnitude.signNeg
#print axioms Peanlib.SignedMagnitude.natAddVal
#print axioms Peanlib.SignedMagnitude.natMulVal
#print axioms Peanlib.SignedMagnitude.natSuccVal
#print axioms Peanlib.SignedMagnitude.natEqVal
#print axioms Peanlib.SignedMagnitude.natLeVal
#print axioms Peanlib.SignedMagnitude.natLtVal
#print axioms Peanlib.SignedMagnitude.natCastVal
#print axioms Peanlib.SignedMagnitude.tsubPos
#print axioms Peanlib.SignedMagnitude.tsubNeg

#print axioms Peanlib.SignedMagnitude.disjBridge
#print axioms Peanlib.SignedMagnitude.conjBridge
