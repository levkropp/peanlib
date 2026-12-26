import BinaryNat
import BinaryGraphHost
import BinaryCmpClean
import QuadDifference
import Mathlib.Data.Num.ZNum
namespace Peanlib.CheckedBinaryCompare
open Peanlib.BinaryNat Peanlib.Compare
structure CmpCert : Prop where
 strictBits : ∀ (a b e f:Nat),nle a.succ b→nle e 1→nle f 1→nle (a+a+e).succ (b+b+f)
 equalBits : ∀ (a b e f:Nat),a=b→nle e.succ f→nle (a+a+e).succ (b+b+f)
 positiveBit : ∀ (a e:Nat),nle 1 a→nle 2 (a+a+e)
 noBack : ∀ a b:Nat,nle a.succ b→¬nle b.succ a
 noEq : ∀ a b:Nat,nle a.succ b→a≠b
 leIff : ∀ a b:Nat,nPair (nle a b→¬nle b.succ a) (¬nle b.succ a→nle a b)
theorem bitLt (C:CmpCert) {a b:Nat} (h:a<b) (e f:Nat) (he:e≤1) (hf:f≤1) : a+a+e<b+b+f :=
 (nltIff _ _).mp (C.strictBits a b e f ((nltIff _ _).mpr h) ((nleIff _ _).mpr he) ((nleIff _ _).mpr hf))
theorem bitEqLt (C:CmpCert) {a b:Nat} (h:a=b) : a+a<b+b+1 :=
 (nltIff _ _).mp (C.equalBits a b 0 1 h ((nltIff _ _).mpr (Nat.succ_pos 0)))
theorem bitPos (C:CmpCert) (a:PosNum) (e:Nat) : 1<pVal a+pVal a+e :=
 (nltIff _ _).mp (C.positiveBit (pVal a) e ((nltIff _ _).mpr (pPositive a)))
theorem noBackCF (C:CmpCert) {a b:Nat} (h:a<b) : ¬b<a :=
 fun k=>C.noBack a b ((nltIff _ _).mpr h) ((nltIff _ _).mpr k)
theorem noEqCF (C:CmpCert) {a b:Nat} (h:a<b) : a≠b := C.noEq a b ((nltIff _ _).mpr h)
theorem natLeCF (C:CmpCert) (a b:Nat) : a≤b↔¬b<a := by
 have h: (a≤b→¬b<a) ∧ (¬b<a→a≤b) :=
   (nAndIff (imp_congr (nleIff _ _) (imp_congr (nltIff _ _) Iff.rfl)) (imp_congr (imp_congr (nltIff _ _) Iff.rfl) (nleIff _ _))).mp (C.leIff a b)
 exact ⟨h.1,h.2⟩
abbrev pSound (a b:PosNum) : Prop := Ordering.casesOn (pCmpClean a b) (pVal a<pVal b) (a=b) (pVal b<pVal a)
theorem pCmp (C:CmpCert) : ∀ a b:PosNum,pSound a b
 | .one,.one => rfl
 | .one,.bit0 b => bitPos C b 0
 | .one,.bit1 b => bitPos C b 1
 | .bit0 a,.one => bitPos C a 0
 | .bit1 a,.one => bitPos C a 1
 | .bit0 a,.bit0 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (pCmpClean a b) (pVal (.bit0 a)<pVal (.bit0 b)) (PosNum.bit0 a=PosNum.bit0 b) (pVal (.bit0 b)<pVal (.bit0 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 0 0 (Nat.zero_le _) (Nat.zero_le _)
   | eq => rw [e] at h; exact congrArg PosNum.bit0 h
   | gt => rw [e] at h; exact bitLt C h 0 0 (Nat.zero_le _) (Nat.zero_le _)
 | .bit0 a,.bit1 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (Ordering.casesOn (pCmpClean a b) Ordering.lt Ordering.lt Ordering.gt) (pVal (.bit0 a)<pVal (.bit1 b)) (PosNum.bit0 a=PosNum.bit1 b) (pVal (.bit1 b)<pVal (.bit0 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 0 1 (Nat.zero_le _) (Nat.le_refl _)
   | eq => rw [e] at h; exact bitEqLt C (congrArg pVal h)
   | gt => rw [e] at h; exact bitLt C h 1 0 (Nat.le_refl _) (Nat.zero_le _)
 | .bit1 a,.bit0 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (Ordering.casesOn (pCmpClean a b) Ordering.lt Ordering.gt Ordering.gt) (pVal (.bit1 a)<pVal (.bit0 b)) (PosNum.bit1 a=PosNum.bit0 b) (pVal (.bit0 b)<pVal (.bit1 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 1 0 (Nat.le_refl _) (Nat.zero_le _)
   | eq => rw [e] at h; exact bitEqLt C (congrArg pVal h.symm)
   | gt => rw [e] at h; exact bitLt C h 0 1 (Nat.zero_le _) (Nat.le_refl _)
 | .bit1 a,.bit1 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (pCmpClean a b) (pVal (.bit1 a)<pVal (.bit1 b)) (PosNum.bit1 a=PosNum.bit1 b) (pVal (.bit1 b)<pVal (.bit1 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 1 1 (Nat.le_refl _) (Nat.le_refl _)
   | eq => rw [e] at h; exact congrArg PosNum.bit1 h
   | gt => rw [e] at h; exact bitLt C h 1 1 (Nat.le_refl _) (Nat.le_refl _)
abbrev nSound (a b:Num) : Prop := Ordering.casesOn (nCmpClean a b) (nVal a<nVal b) (a=b) (nVal b<nVal a)
theorem nCmp (C:CmpCert) (a b:Num) : nSound a b := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b => exact pPositive b
 | pos a =>
   cases b with
   | zero => exact pPositive a
   | pos b =>
     have h:=pCmp C a b
     unfold pSound at h
     change Ordering.casesOn (pCmpClean a b) (pVal a<pVal b) (Num.pos a=Num.pos b) (pVal b<pVal a)
     cases e:pCmpClean a b with
     | lt => rw [e] at h; exact h
     | eq => rw [e] at h; exact congrArg Num.pos h
     | gt => rw [e] at h; exact h
abbrev soundNat (a b:Nat) (o:Ordering) : Prop := Ordering.casesOn o (a<b) (a=b) (b<a)
theorem pCmpNat (C:CmpCert) (a b:PosNum) : soundNat (pVal a) (pVal b) (pCmpClean a b) := by
 have h:=pCmp C a b
 unfold pSound at h
 unfold soundNat
 cases e:pCmpClean a b with
 | lt => rw [e] at h; exact h
 | eq => rw [e] at h; exact congrArg pVal h
 | gt => rw [e] at h; exact h
theorem nCmpNat (C:CmpCert) (a b:Num) : soundNat (nVal a) (nVal b) (nCmpClean a b) := by
 have h:=nCmp C a b
 unfold nSound at h
 unfold soundNat
 cases e:nCmpClean a b with
 | lt => rw [e] at h; exact h
 | eq => rw [e] at h; exact congrArg nVal h
 | gt => rw [e] at h; exact h
theorem ordLt (C:CmpCert) {a b:Nat} (o:Ordering) (h:soundNat a b o) : a<b↔o=.lt := by
 cases o with
 | lt => exact ⟨fun _=>rfl,fun _=>h⟩
 | eq =>
   exact ⟨fun p=>False.elim (noEqCF C p h),fun e=>False.elim (Ordering.noConfusion e)⟩
 | gt =>
   exact ⟨fun p=>False.elim (noBackCF C h p),fun e=>False.elim (Ordering.noConfusion e)⟩
theorem ordEq (C:CmpCert) {a b:Nat} (o:Ordering) (h:soundNat a b o) : o=.eq↔a=b := by
 cases o with
 | lt => exact ⟨fun e=>False.elim (Ordering.noConfusion e),fun e=>False.elim (noEqCF C h e)⟩
 | eq => exact ⟨fun _=>h,fun _=>rfl⟩
 | gt => exact ⟨fun e=>False.elim (Ordering.noConfusion e),fun e=>False.elim (noEqCF C h e.symm)⟩
theorem ordSwap (C:CmpCert) {a b:Nat} (o q:Ordering) (h:soundNat a b o) (k:soundNat b a q) : o.swap=q := by
 cases o with
 | lt =>
   cases q with
   | lt => exact False.elim (noBackCF C h k)
   | eq => exact False.elim (noEqCF C h k.symm)
   | gt => rfl
 | eq =>
   cases q with
   | lt => exact False.elim (noEqCF C k h.symm)
   | eq => rfl
   | gt => exact False.elim (noEqCF C k h)
 | gt =>
   cases q with
   | lt => rfl
   | eq => exact False.elim (noEqCF C h k)
   | gt => exact False.elim (noBackCF C k h)
theorem pLtCF (C:CmpCert) (a b:PosNum) : pVal a<pVal b↔pLt a b :=
 ordLt C (pCmpClean a b) (pCmpNat C a b)
theorem pLeCF (C:CmpCert) (a b:PosNum) : pVal a≤pVal b↔pLe a b := by
 refine (natLeCF C _ _).trans ?_
 exact ⟨fun h k=>h ((pLtCF C b a).mpr k),fun h k=>h ((pLtCF C b a).mp k)⟩
theorem pEqCF (C:CmpCert) (a b:PosNum) : pCmpClean a b=.eq↔a=b :=
 (ordEq C (pCmpClean a b) (pCmpNat C a b)).trans ⟨pInj a b,congrArg pVal⟩
theorem pSwapCF (C:CmpCert) (a b:PosNum) : (pCmpClean a b).swap=pCmpClean b a :=
 ordSwap C _ _ (pCmpNat C a b) (pCmpNat C b a)
theorem nLtCF (C:CmpCert) (a b:Num) : nVal a<nVal b↔nLt a b :=
 ordLt C (nCmpClean a b) (nCmpNat C a b)
theorem nLeCF (C:CmpCert) (a b:Num) : nVal a≤nVal b↔nLe a b := by
 refine (natLeCF C _ _).trans ?_
 exact ⟨fun h k=>h ((nLtCF C b a).mpr k),fun h k=>h ((nLtCF C b a).mp k)⟩
theorem nEqCF (C:CmpCert) (a b:Num) : nCmpClean a b=.eq↔a=b :=
 (ordEq C (nCmpClean a b) (nCmpNat C a b)).trans ⟨nInj a b,congrArg nVal⟩
theorem nSwapCF (C:CmpCert) (a b:Num) : (nCmpClean a b).swap=nCmpClean b a :=
 ordSwap C _ _ (nCmpNat C a b) (nCmpNat C b a)
theorem swapNotLt (o:Ordering) : o.swap≠.lt↔o≠.gt := by
 cases o with
 | lt => exact ⟨fun _ h=>Ordering.noConfusion h,fun _ h=>Ordering.noConfusion h⟩
 | eq => exact ⟨fun _ h=>Ordering.noConfusion h,fun _ h=>Ordering.noConfusion h⟩
 | gt => exact ⟨fun h _=>h rfl,fun h _=>h rfl⟩
theorem pLeCmpCF (C:CmpCert) (a b:PosNum) : pLe a b↔pCmpClean a b≠.gt := by
 change (pCmpClean b a≠.lt)↔_
 rw [← pSwapCF C a b]
 exact swapNotLt _
theorem nLeCmpCF (C:CmpCert) (a b:Num) : nLe a b↔nCmpClean a b≠.gt := by
 change (nCmpClean b a≠.lt)↔_
 rw [← nSwapCF C a b]
 exact swapNotLt _

def pInt (p:PosNum) : Int := @castPosNum Int ⟨Int.ofNat 1⟩ ⟨Int.add⟩ p
def zInt (z:ZNum) : Int := @castZNum Int ⟨Int.ofNat 0⟩ ⟨Int.ofNat 1⟩ ⟨Int.add⟩ ⟨Int.neg⟩ z
def zP : ZNum→Nat
 | .zero => 0
 | .pos p => pVal p
 | .neg _ => 0
def zN : ZNum→Nat
 | .zero => 0
 | .pos _ => 0
 | .neg p => pVal p
theorem pIntVal : ∀ a:PosNum,pInt a=Int.ofNat (pVal a)
 | .one => rfl
 | .bit0 a => by
   change pInt a+pInt a=Int.ofNat (pVal a+pVal a)
   rw [pIntVal a]; rfl
 | .bit1 a => by
   change pInt a+pInt a+1=Int.ofNat (pVal a+pVal a+1)
   rw [pIntVal a]; rfl
open Peanlib.CheckedQuad.Difference
theorem zIntVal (z:ZNum) : zInt z=value (zP z) (zN z) := by
 cases z with
 | zero => rfl
 | pos p =>
   change pInt p=value (pVal p) 0
   exact (pIntVal p).trans (pos _).symm
 | neg p =>
   change -pInt p=value 0 (pVal p)
   rw [pIntVal]
   exact (negative _).symm
theorem zIntLe (x y:ZNum) : zInt x≤zInt y↔zP x+zN y≤zN x+zP y := by
 rw [zIntVal,zIntVal]
 exact Peanlib.CheckedQuad.Difference.le _ _ _ _
theorem zIntLt (x y:ZNum) : zInt x<zInt y↔zP x+zN y<zN x+zP y := by
 rw [zIntVal,zIntVal]
 change value (zP x) (zN x)+1≤value (zP y) (zN y) ↔ _
 change value (zP x) (zN x)+Int.ofNat 1≤value (zP y) (zN y) ↔ _
 rw [← pos 1,← Peanlib.CheckedQuad.Difference.add]
 have h:=Peanlib.CheckedQuad.Difference.le (zP x+1) (zN x+0) (zP y) (zN y)
 rw [Nat.add_zero,Nat.add_right_comm (zP x) 1 (zN y)] at h
 exact h
abbrev zSound (a b:ZNum) : Prop := Ordering.casesOn (zCmpClean a b) (zInt a<zInt b) (a=b) (zInt b<zInt a)
theorem zCmp (C:CmpCert) (a b:ZNum) : zSound a b := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b =>
     change zInt .zero<zInt (.pos b)
     apply (zIntLt _ _).mpr
     change 0<0+pVal b
     rw [Nat.zero_add]; exact pPositive b
   | neg b =>
     change zInt (.neg b)<zInt .zero
     apply (zIntLt _ _).mpr
     change 0<pVal b
     exact pPositive b
 | pos a =>
   cases b with
   | zero =>
     change zInt .zero<zInt (.pos a)
     apply (zIntLt _ _).mpr
     change 0<0+pVal a
     rw [Nat.zero_add]; exact pPositive a
   | pos b =>
     have h:=pCmp C a b
     unfold pSound at h
     change Ordering.casesOn (pCmpClean a b) (zInt (.pos a)<zInt (.pos b)) (ZNum.pos a=ZNum.pos b) (zInt (.pos b)<zInt (.pos a))
     cases e:pCmpClean a b with
     | lt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change pVal a<0+pVal b
       rw [Nat.zero_add]; exact h
     | eq => rw [e] at h; exact congrArg ZNum.pos h
     | gt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change pVal b<0+pVal a
       rw [Nat.zero_add]; exact h
   | neg b =>
     change zInt (.neg b)<zInt (.pos a)
     apply (zIntLt _ _).mpr
     change 0<pVal b+pVal a
     exact Nat.lt_of_lt_of_le (pPositive b) (Nat.le_add_right _ _)
 | neg a =>
   cases b with
   | zero =>
     change zInt (.neg a)<zInt .zero
     apply (zIntLt _ _).mpr
     change 0<pVal a
     exact pPositive a
   | pos b =>
     change zInt (.neg a)<zInt (.pos b)
     apply (zIntLt _ _).mpr
     change 0<pVal a+pVal b
     exact Nat.lt_of_lt_of_le (pPositive a) (Nat.le_add_right _ _)
   | neg b =>
     have h:=pCmp C b a
     unfold pSound at h
     change Ordering.casesOn (pCmpClean b a) (zInt (.neg a)<zInt (.neg b)) (ZNum.neg a=ZNum.neg b) (zInt (.neg b)<zInt (.neg a))
     cases e:pCmpClean b a with
     | lt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change 0+pVal b<pVal a
       rw [Nat.zero_add]; exact h
     | eq => rw [e] at h; exact congrArg ZNum.neg h.symm
     | gt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change 0+pVal a<pVal b
       rw [Nat.zero_add]; exact h
theorem zCmpNat (C:CmpCert) (a b:ZNum) : soundNat (zP a+zN b) (zN a+zP b) (zCmpClean a b) := by
 have h:=zCmp C a b
 unfold zSound at h
 unfold soundNat
 cases e:zCmpClean a b with
 | lt => rw [e] at h; exact (zIntLt _ _).mp h
 | eq =>
   rw [e] at h
   rw [h]
   exact Nat.add_comm _ _
 | gt =>
   rw [e] at h
   have q: zP b+zN a<zN b+zP a := (zIntLt _ _).mp h
   change zN a+zP b<zP a+zN b
   rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]
   exact q
theorem zLtCF (C:CmpCert) (a b:ZNum) : zInt a<zInt b↔zLt a b :=
 (zIntLt a b).trans (ordLt C _ (zCmpNat C a b))
theorem zLeCF (C:CmpCert) (a b:ZNum) : zInt a≤zInt b↔zLe a b := by
 refine (zIntLe a b).trans ((natLeCF C _ _).trans ?_)
 constructor
 · intro h k
   have q:= (zIntLt b a).mp ((zLtCF C b a).mpr k)
   exact h (by rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]; exact q)
 · intro h q
   apply h
   apply (zLtCF C b a).mp
   apply (zIntLt b a).mpr
   rw [Nat.add_comm (zP b),Nat.add_comm (zN b)]
   exact q
end Peanlib.CheckedBinaryCompare
#print axioms Peanlib.CheckedBinaryCompare.pCmp
#print axioms Peanlib.CheckedBinaryCompare.nCmp
#print axioms Peanlib.CheckedBinaryCompare.pLtCF
#print axioms Peanlib.CheckedBinaryCompare.pLeCF
#print axioms Peanlib.CheckedBinaryCompare.pEqCF
#print axioms Peanlib.CheckedBinaryCompare.pSwapCF
#print axioms Peanlib.CheckedBinaryCompare.nLtCF
#print axioms Peanlib.CheckedBinaryCompare.nLeCF
#print axioms Peanlib.CheckedBinaryCompare.nEqCF
#print axioms Peanlib.CheckedBinaryCompare.nSwapCF
#print axioms Peanlib.CheckedBinaryCompare.pLeCmpCF
#print axioms Peanlib.CheckedBinaryCompare.nLeCmpCF

#print axioms Peanlib.CheckedBinaryCompare.zCmp
#print axioms Peanlib.CheckedBinaryCompare.zLtCF
#print axioms Peanlib.CheckedBinaryCompare.zLeCF
