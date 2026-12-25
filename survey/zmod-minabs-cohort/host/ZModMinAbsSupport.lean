import ZModIntArithSupport
import Mathlib.Data.ZMod.ValMinAbs
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

def zmin (n:Nat) : ZMod n→Int :=
  Nat.casesOn n id (fun m a=>if a.val≤m.succ/2 then Int.ofNat a.val else Int.sub (Int.ofNat a.val) (Int.ofNat m.succ))

theorem zminPosCF (n:Nat) (a:ZMod n.succ) :
    zmin n.succ a=if a.val≤n.succ/2 then Int.ofNat a.val else Int.sub (Int.ofNat a.val) (Int.ofNat n.succ) := rfl

def HalfBoundCert:Prop := ∀ m q r a k:Nat, m=2*q+r → a+k=m → nle r.succ 2 →
  nPair (nle a q → nPair (nle a k) (nle (2*a) m))
    (nle q.succ a → nPair (nle k q) (nle (2*k).succ m))

theorem halfBoundsCF (H:HalfBoundCert) (m a:Nat) (hm:0<m) (ha:a≤m) :
    (a≤m/2 → a≤m-a ∧ 2*a≤m) ∧ (m/2<a → m-a≤m/2 ∧ 2*(m-a)<m) :=
  (nAndIff (imp_congr (nleIff _ _) (nAndIff (nleIff _ _) (nleIff _ _)))
    (imp_congr (nltIff _ _) (nAndIff (nleIff _ _) (nltIff _ _)))).mp
    (H m (m/2) (m%2) a (m-a) (splitNat (Nat.succ_pos 1) m).symm (addSub ha) ((nltIff _ _).mpr (Nat.mod_lt m (Nat.succ_pos 1))))

theorem smallModPACF (H:NatSplitCert) (m a:Nat) (ha:a<m) : a%m=a := by
  have hm:=Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have E: m*(a/m)+a%m=m*0+a := (splitNat hm a).trans (by rw [Nat.mul_zero,Nat.zero_add])
  exact (((recoverSplit m (a/m) 0 (a%m) a).mp (H m (a/m) 0 (a%m) a ((nltIff _ _).mpr (Nat.mod_lt a hm)) ((nltIff _ _).mpr ha))).mp E).2

theorem subNatNegAbsCF (a m:Nat) (h:a<m) : (Int.sub (Int.ofNat a) (Int.ofNat m)).natAbs=m-a := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m =>
    change (Int.subNatNat a m.succ).natAbs=m.succ-a
    have N:(m.succ-a)≠0 := fun e=>Nat.ne_of_lt h ((Nat.add_zero a).symm.trans ((congrArg (fun x=>a+x) e).symm.trans (addSub (Nat.le_of_lt h))))
    cases E:m.succ-a with
    | zero => exact False.elim (N E)
    | succ k => rw [Int.subNatNat_of_sub_eq_succ E];rfl

theorem negDiffNonnegFalseCF (a m:Nat) (h:a<m) : ¬0≤Int.sub (Int.ofNat a) (Int.ofNat m) := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m =>
    change ¬0≤Int.subNatNat a m.succ
    have N:(m.succ-a)≠0 := fun e=>Nat.ne_of_lt h ((Nat.add_zero a).symm.trans ((congrArg (fun x=>a+x) e).symm.trans (addSub (Nat.le_of_lt h))))
    cases E:m.succ-a with
    | zero => exact False.elim (N E)
    | succ k => rw [Int.subNatNat_of_sub_eq_succ E]; intro h;cases h

theorem zminCoerceCF (H:NatSplitCert) (n:Nat) (a:ZMod n) : zint n (zmin n a)=a := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h]
      exact castRightInverseCF H n.succ a
    · rw [if_neg h]
      apply (Eq.trans ?_ (castRightInverseCF H n.succ a))
      apply (signedCastEqCF H n.succ _ _).mpr
      have E:=liftedSubModCF n.succ a.val n.succ (Nat.le_refl _)
      rw [Nat.sub_self,Nat.zero_add] at E
      exact E.symm

theorem zminInjectiveCF (H:NatSplitCert) (n:Nat) {a b:ZMod n} (e:zmin n a=zmin n b) : a=b :=
  (zminCoerceCF H n a).symm.trans ((congrArg (zint n) e).trans (zminCoerceCF H n b))

theorem zminZeroCF (n:Nat) : zmin n (zzero n)=0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [zminPosCF]
    have h:(zzero n.succ).val≤n.succ/2 := Nat.zero_le _
    rw [if_pos h];rfl

theorem zminEqZeroCF (H:NatSplitCert) (n:Nat) (a:ZMod n) : zmin n a=0 ↔ a=zzero n := by
  constructor
  · intro e
    exact zminInjectiveCF H n (e.trans (zminZeroCF n).symm)
  · intro e
    exact (congrArg (zmin n) e).trans (zminZeroCF n)

theorem zminNonnegCF (n:Nat) (hn:n≠0) (a:ZMod n) : 0≤zmin n a↔a.val≤n/2 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h]
      exact ⟨fun _=>h,fun _=>Int.ofNat_nonneg _⟩
    · rw [if_neg h]
      exact ⟨fun e=>False.elim (negDiffNonnegFalseCF _ _ a.isLt e),fun e=>False.elim (h e)⟩

theorem zminAbsBoundCF (H:HalfBoundCert) (n:Nat) (hn:n≠0) (a:ZMod n) : (zmin n a).natAbs≤n/2 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h];exact h
    · rw [if_neg h,subNatNegAbsCF a.val n.succ (show a.val<n.succ from a.isLt)]
      exact ((halfBoundsCF H n.succ a.val (Nat.succ_pos _) (Nat.le_of_lt a.isLt)).2 (Nat.lt_of_not_ge h)).1

theorem zminAbsMinCF (H:HalfBoundCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    (zmin n a).natAbs=Nat.min a.val (n-a.val) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [zminPosCF]
    have B:=halfBoundsCF H n.succ a.val (Nat.succ_pos _) (Nat.le_of_lt a.isLt)
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h]
      exact (Nat.min_eq_left (B.1 h).1).symm
    · rw [if_neg h,subNatNegAbsCF a.val n.succ (show a.val<n.succ from a.isLt)]
      exact (minRight (Nat.le_trans (B.2 (Nat.lt_of_not_ge h)).1 (Nat.le_of_lt (Nat.lt_of_not_ge h)))).symm

theorem valEqIteMinCF (n:Nat) (hn:n≠0) (a:ZMod n) :
    Int.ofNat a.val=zmin n a+if a.val≤n/2 then 0 else (n:Int) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h,if_pos h]
      exact (addZeroCF _).symm
    · rw [if_neg h,if_neg h]
      have E:=liftedSubCF n.succ a.val n.succ (Nat.le_refl _)
      rw [Nat.sub_self,Nat.zero_add] at E
      exact E

theorem zminNatLeHalfCF (H:NatSplitCert) (n a:Nat) (ha:a≤n/2) :
    zmin n (zcast n a)=Int.ofNat a := by
  cases n with
  | zero => rfl
  | succ n =>
    have hm:a<n.succ:=Nat.lt_of_le_of_lt ha (Peanlib.ScopeListSum.digitDecrease (Nat.le_refl 2) (Nat.succ_pos n))
    change (if a%n.succ≤n.succ/2 then Int.ofNat (a%n.succ) else Int.ofNat (a%n.succ)-(n.succ:Int))=_
    rw [smallModPACF H _ _ hm,if_pos ha]

theorem zminNatHalfLtCF (H:NatSplitCert) (n a:Nat) (ha:n/2<a) (hb:a<n) :
    zmin n (zcast n a)=Int.ofNat a-(n:Int) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hb)
  | succ n =>
    change (if a%n.succ≤n.succ/2 then Int.ofNat (a%n.succ) else Int.ofNat (a%n.succ)-(n.succ:Int))=_
    rw [smallModPACF H _ _ hb,if_neg (Nat.not_le_of_lt ha)]

theorem zminNatEqSelfCF (H:NatSplitCert) (B:HalfBoundCert) (n a:Nat) (hn:n≠0) :
    zmin n (zcast n a)=Int.ofNat a↔a≤n/2 := by
  constructor
  · intro h
    have E:=zminAbsBoundCF B n hn (zcast n a)
    rw [h] at E
    exact E
  · exact zminNatLeHalfCF H n a

theorem zminAbsCastCF (H:NatSplitCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    zcast n (zmin n a).natAbs=(if a.val≤n/2 then a else zneg n a) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h,if_pos h]
      exact (signedCastNatCF n.succ a.val).symm.trans (castRightInverseCF H n.succ a)
    · rw [if_neg h,if_neg h,subNatNegAbsCF a.val n.succ (show a.val<n.succ from a.isLt)]
      rfl


theorem zminZeroPACF (H:NatSplitCert) (n:Nat) : zmin n (zzero n)=0 := by
  cases n with
  | zero => exact zminCoerceCF H 0 (Int.ofNat 0)
  | succ n =>
    rw [zminPosCF]
    have h:(zzero n.succ).val≤n.succ/2 := Nat.zero_le _
    rw [if_pos h]
    exact congrArg Int.ofNat (smallModPACF H n.succ 0 (Nat.succ_pos _))

theorem zminNonnegPACF (H:HalfBoundCert) (S:NatSplitCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    0≤zmin n a↔a.val≤n/2 := by
  constructor
  · intro h
    have B:=zminAbsBoundCF H n hn a
    have C:=zminCoerceCF S n a
    cases e:zmin n a with
    | negSucc k => rw [e] at h;cases h
    | ofNat k =>
      rw [e] at B C
      have D:k≤n/2 := B
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n =>
        have hb:k<n.succ := Nat.lt_of_le_of_lt D (Peanlib.ScopeListSum.digitDecrease (Nat.le_refl 2) (Nat.succ_pos n))
        have E:zcast n.succ k=a := (signedCastNatCF n.succ k).symm.trans C
        have F:k%n.succ=a.val := congrArg Fin.val E
        rw [smallModPACF S n.succ k hb] at F
        rw [←F]
        exact D
  · exact (zminNonnegCF n hn a).mpr

theorem subAsNegCF (a m:Nat) (h:a<m) : Int.sub (Int.ofNat a) (Int.ofNat m)=-(Int.ofNat (m-a)) := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m =>
    change Int.subNatNat a m.succ=-(Int.ofNat (m.succ-a))
    have N:(m.succ-a)≠0 := fun e=>Nat.ne_of_lt h ((Nat.add_zero a).symm.trans ((congrArg (fun x=>a+x) e).symm.trans (addSub (Nat.le_of_lt h))))
    cases E:m.succ-a with
    | zero => exact False.elim (N E)
    | succ k => rw [Int.subNatNat_of_sub_eq_succ E];rfl

theorem intNatLeCF (a b:Nat) : (Int.ofNat a)≤Int.ofNat b ↔ a≤b := by
  have H:=le_iff (natCode a) (natCode b)
  rw [natCode_correct,natCode_correct] at H
  change (a+0≤0+b)↔_ at H
  rw [Nat.add_zero,Nat.zero_add] at H
  exact H.symm

theorem negNatLtCF (a b:Nat) : -(a:Int)< -(b:Int) ↔ b<a := by
  have H:=rawLtIff (rawNeg (natCode a)) (rawNeg (natCode b))
  rw [neg_correct _ (natCode_correct a),neg_correct _ (natCode_correct b)] at H
  change (0+b<a+0)↔_ at H
  rw [Nat.zero_add,Nat.add_zero] at H
  exact H.symm

theorem negVsNatLtCF (a b:Nat) (ha:0<a) : -(a:Int)<(b:Int) := by
  have H:=rawLtIff (rawNeg (natCode a)) (natCode b)
  rw [neg_correct _ (natCode_correct a),natCode_correct] at H
  apply H.mp
  change 0+0<a+b
  exact Nat.add_pos_left ha _

theorem negVsNatLeCF (a b:Nat) : -(a:Int)≤(b:Int) := by
  have H:=le_iff (rawNeg (natCode a)) (natCode b)
  rw [neg_correct _ (natCode_correct a),natCode_correct] at H
  apply H.mp
  exact Nat.zero_le _

theorem negNatMulTwoCF (k:Nat) : (-Int.ofNat k)*(2:Int)=-(Int.ofNat (k*2)) := by
  cases k <;> rfl

theorem zminRangeCF (H:HalfBoundCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    -(n:Int)<zmin n a*2 ∧ zmin n a*2≤(n:Int) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    have B:=halfBoundsCF H n.succ a.val (Nat.succ_pos _) (Nat.le_of_lt a.isLt)
    rw [zminPosCF]
    by_cases h:a.val≤n.succ/2
    · rw [if_pos h]
      change -(Int.ofNat n.succ)<Int.ofNat (a.val*2) ∧ Int.ofNat (a.val*2)≤Int.ofNat n.succ
      exact ⟨negVsNatLtCF _ _ (Nat.succ_pos _), (intNatLeCF _ _).mpr ((Nat.mul_comm a.val 2).trans_le (B.1 h).2)⟩
    · rw [if_neg h,subAsNegCF a.val n.succ (show a.val<n.succ from a.isLt),negNatMulTwoCF]
      have e:= (B.2 (Nat.lt_of_not_ge h)).2
      exact ⟨(negNatLtCF _ _).mpr ((Nat.mul_comm (n.succ-a.val) 2).trans_lt e),negVsNatLeCF _ _⟩
end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zmin
#print axioms Peanlib.ZModInt.halfBoundsCF
#print axioms Peanlib.ZModInt.smallModPACF
#print axioms Peanlib.ZModInt.subNatNegAbsCF
#print axioms Peanlib.ZModInt.negDiffNonnegFalseCF
#print axioms Peanlib.ZModInt.zminCoerceCF
#print axioms Peanlib.ZModInt.zminInjectiveCF
#print axioms Peanlib.ZModInt.zminZeroCF
#print axioms Peanlib.ZModInt.zminEqZeroCF
#print axioms Peanlib.ZModInt.zminNonnegCF
#print axioms Peanlib.ZModInt.zminAbsBoundCF
#print axioms Peanlib.ZModInt.zminAbsMinCF
#print axioms Peanlib.ZModInt.valEqIteMinCF
#print axioms Peanlib.ZModInt.zminNatLeHalfCF
#print axioms Peanlib.ZModInt.zminNatHalfLtCF
#print axioms Peanlib.ZModInt.zminNatEqSelfCF
#print axioms Peanlib.ZModInt.zminAbsCastCF

#print axioms Peanlib.ZModInt.zminZeroPACF
#print axioms Peanlib.ZModInt.zminNonnegPACF

#print axioms Peanlib.ZModInt.subAsNegCF
#print axioms Peanlib.ZModInt.intNatLeCF
#print axioms Peanlib.ZModInt.negNatLtCF
#print axioms Peanlib.ZModInt.negVsNatLtCF
#print axioms Peanlib.ZModInt.negVsNatLeCF
#print axioms Peanlib.ZModInt.negNatMulTwoCF
#print axioms Peanlib.ZModInt.zminRangeCF
