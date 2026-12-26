import ZModMinAbsSupport
import ModeqPort_89db5769f79d04b3
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem natLeTwiceCF (a:Nat) : a≤2*a := by rw [natDoubleCF];exact Nat.le_add_right _ _

theorem natHalfOfTwiceCF (B:HalfBoundCert) (m a:Nat) (hm:0<m) (ha:2*a≤m) : a≤m/2 := by
  have la:=Nat.le_trans (natLeTwiceCF a) ha
  by_cases h:a≤m/2
  · exact h
  · have lt:=Nat.lt_of_not_ge h
    have klt:=Nat.lt_of_le_of_lt ((halfBoundsCF B m a hm la).2 lt).1 lt
    have e: m<2*a := by rw [natDoubleCF,←addSub la];exact Nat.add_lt_add_left klt _
    exact False.elim (Nat.not_lt_of_ge ha e)

theorem addLeftCancelCF {n a b:Nat} (e:n+a=n+b) : a=b := by
  induction n with
  | zero => rw [Nat.zero_add,Nat.zero_add] at e;exact e
  | succ n ih => rw [Nat.succ_add,Nat.succ_add] at e;exact ih (Nat.succ.inj e)

theorem complementHalfCF (B:HalfBoundCert) (m a:Nat) (hm:0<m) (ha:2*a<m) : m/2<m-a := by
  have la:=Nat.lt_of_le_of_lt (natLeTwiceCF a) ha
  have E:a+(m-a)=m:=addSub (Nat.le_of_lt la)
  have hma:m-a≤m:=Nat.sub_le _ _
  by_cases h:m-a≤m/2
  · have k:= ((halfBoundsCF B m (m-a) hm hma).1 h).1
    have F: m-(m-a)=a:= by
      apply addLeftCancelCF (n:=m-a)
      rw [addSub hma,Nat.add_comm (m-a) a,E]
    rw [F] at k
    have contra:m≤2*a:=by rw [natDoubleCF,←E];exact Nat.add_le_add_left k a
    exact False.elim (Nat.not_lt_of_ge contra ha)
  · exact Nat.lt_of_not_ge h

theorem zminRangeInverseCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (hn:n≠0) (y:Int)
    (R:-(n:Int)<y*2 ∧ y*2≤(n:Int)) : zmin n (zint n y)=y := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    cases y with
    | ofNat a =>
      have h:2*a≤m.succ:= (Nat.mul_comm 2 a).trans_le ((intNatLeCF (a*2) m.succ).mp R.2)
      rw [show zint m.succ (Int.ofNat a)=zcast m.succ a from signedCastNatCF m.succ a]
      exact zminNatLeHalfCF S _ _ (natHalfOfTwiceCF B _ _ (Nat.succ_pos m) h)
    | negSucc a =>
      let k:=a.succ
      have hneg:Int.negSucc a=-(Int.ofNat k):=rfl
      rw [hneg,negNatMulTwoCF] at R
      have h:2*k<m.succ:=(Nat.mul_comm 2 k).trans_lt ((negNatLtCF m.succ (k*2)).mp R.1)
      have bk:k<m.succ:=Nat.lt_of_le_of_lt (natLeTwiceCF k) h
      have komp:m.succ-k<m.succ := Nat.sub_lt (Nat.succ_pos m) (Nat.succ_pos a)
      have E:zint m.succ (Int.negSucc a)=zcast m.succ (m.succ-k):=by
        apply finEqCF
        change (if 0≤Int.negSucc a then (⟨k%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-k%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val=(m.succ-k)%m.succ
        have hn:¬0≤Int.negSucc a:=fun h=>by cases h
        rw [if_neg hn,smallModPACF S _ _ bk]
      rw [E,zminNatHalfLtCF S _ _ (complementHalfCF B _ _ (Nat.succ_pos m) h) komp]
      change Int.sub (Int.ofNat (m.succ-k)) (Int.ofNat m.succ)=Int.negSucc a
      rw [subAsNegCF _ _ komp]
      have F:m.succ-(m.succ-k)=k:=by
        apply addLeftCancelCF (n:=m.succ-k)
        rw [addSub (Nat.sub_le _ _),Nat.add_comm (m.succ-k) k,addSub (Nat.le_of_lt bk)]
      rw [F]
      rfl

theorem zminSpecCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (hn:n≠0) (x:ZMod n) (y:Int) :
    zmin n x=y ↔ x=zint n y ∧ (-(n:Int)<y*2 ∧ y*2≤(n:Int)) := by
  constructor
  · intro h
    rw [←h]
    exact ⟨(zminCoerceCF S n x).symm,zminRangeCF B n hn x⟩
  · intro h
    rw [h.1]
    exact zminRangeInverseCF S B n hn y h.2

theorem zminPosAnyCF (n:Nat) (hn:n≠0) (a:ZMod n) :
  zmin n a=if a.val≤n/2 then Int.ofNat a.val else (Int.ofNat a.val)-(n:Int) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m => rfl

theorem zminPosAnyPACF (S:NatSplitCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    zmin n a=if a.val≤n/2 then Int.ofNat a.val else Int.ofNat a.val-(n:Int) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    have E:zcast m.succ a.val=a:=(signedCastNatCF _ _).symm.trans (castRightInverseCF S m.succ a)
    by_cases h:a.val≤m.succ/2
    · rw [if_pos h]
      exact (congrArg (zmin m.succ) E.symm).trans (zminNatLeHalfCF S _ _ h)
    · rw [if_neg h]
      exact (congrArg (zmin m.succ) E.symm).trans (zminNatHalfLtCF S _ _ (Nat.lt_of_not_ge h) a.isLt)

theorem valEqIteMinPACF (S:NatSplitCert) (n:Nat) (hn:n≠0) (a:ZMod n) :
    Int.ofNat a.val=zmin n a+(Int.ofNat (if a.val≤n/2 then 0 else n)) := by
  rw [zminPosAnyPACF S n hn a]
  cases (Nat.decLe a.val (n/2)) with
  | isTrue h => rw [if_pos h,if_pos h];exact (addZeroCF _).symm
  | isFalse h =>
    rw [if_neg h,if_neg h]
    have E:=liftedSubCF n a.val n (Nat.le_refl _)
    rw [Nat.sub_self,Nat.zero_add] at E
    exact E

theorem zminDoubleEqCF (B:HalfBoundCert) (n:Nat) (a:ZMod n) :
    zmin n a*2=(n:Int) ↔ 2*a.val=n := by
  cases n with
  | zero =>
    cases a with
    | ofNat a =>
      constructor
      · intro h
        have e:a*2=0:=Int.ofNat.inj h
        exact (Nat.mul_comm 2 a).trans e
      · intro h
        exact congrArg Int.ofNat ((Nat.mul_comm a 2).trans h)
    | negSucc a =>
      constructor
      · intro h;cases h
      · intro h
        exact False.elim (Nat.not_lt_zero _ (h ▸ Nat.lt_of_lt_of_le (Nat.succ_pos a) (natLeTwiceCF a.succ)))
  | succ m =>
    rw [zminPosCF]
    by_cases h:a.val≤m.succ/2
    · rw [if_pos h]
      constructor
      · intro e
        exact (Nat.mul_comm 2 a.val).trans (Int.ofNat.inj e)
      · intro e
        exact congrArg Int.ofNat ((Nat.mul_comm a.val 2).trans e)
    · rw [if_neg h,subAsNegCF a.val m.succ (show a.val<m.succ from a.isLt),negNatMulTwoCF]
      constructor
      · intro e
        have hp: m.succ-a.val≠0:= fun e=>Nat.ne_of_lt a.isLt ((Nat.add_zero a.val).symm.trans ((congrArg (fun x=>a.val+x) e).symm.trans (addSub (Nat.le_of_lt a.isLt))))
        cases ek:m.succ-a.val with
        | zero => exact False.elim (hp ek)
        | succ k => rw [ek] at e;cases e
      · intro e
        exact False.elim (h (natHalfOfTwiceCF B _ _ (Nat.succ_pos m) (Nat.le_of_eq e)))

theorem modSelfPACF (S:NatSplitCert) (m:Nat) (hm:0<m) : m%m=0 := by
  have E:m*(m/m)+m%m=m*1+0:=(splitNat hm m).trans (by rw [Nat.mul_one,Nat.add_zero])
  exact (((recoverSplit m (m/m) 1 (m%m) 0).mp (S m (m/m) 1 (m%m) 0 ((nltIff _ _).mpr (Nat.mod_lt m hm)) ((nltIff _ _).mpr hm))).mp E).2

theorem zintNegNatCF (S:NatSplitCert) (n a:Nat) : zint n (-(Int.ofNat a))=zneg n (zint n (Int.ofNat a)) := by
  cases n with
  | zero => rfl
  | succ m =>
    cases a with
    | zero =>
      apply finEqCF
      change (if 0≤(0:Int) then (⟨0%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-0%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val=(m.succ-(if 0≤(0:Int) then (⟨0%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-0%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val)%m.succ
      rw [if_pos (show 0≤(0:Int) from Int.ofNat_nonneg 0)]
      change 0%m.succ=(m.succ-0%m.succ)%m.succ
      rw [smallModPACF S _ 0 (Nat.succ_pos m),Nat.sub_zero]
      exact (modSelfPACF S _ (Nat.succ_pos m)).symm
    | succ a =>
      apply finEqCF
      change (if 0≤Int.negSucc a then (⟨a.succ%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-a.succ%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val=(m.succ-(if 0≤Int.ofNat a.succ then (⟨a.succ%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-a.succ%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val)%m.succ
      have hp:0≤Int.ofNat a.succ:=Int.ofNat_nonneg _
      rw [if_pos hp,if_neg (show ¬0≤Int.negSucc a from fun q=>by cases q)]

theorem znegInvolCF (S:NatSplitCert) (n:Nat) (x:ZMod n) : zneg n (zneg n x)=x := by
  cases n with
  | zero => change Int.neg (Int.neg x)=x;cases x with
    | ofNat a => cases a <;> rfl
    | negSucc a => rfl
  | succ m =>
    apply finEqCF
    change (m.succ-(m.succ-x.val)%m.succ)%m.succ=x.val
    cases (Nat.decEq x.val 0) with
    | isTrue h =>
      rw [h,Nat.sub_zero,modSelfPACF S m.succ (Nat.succ_pos m),Nat.sub_zero,modSelfPACF S m.succ (Nat.succ_pos m)]
    | isFalse h =>
      have hp:0<x.val:=Nat.pos_of_ne_zero h
      have kl:m.succ-x.val<m.succ:=Nat.sub_lt (Nat.succ_pos m) hp
      rw [smallModPACF S _ _ kl]
      have E:m.succ-(m.succ-x.val)=x.val:=by
        apply addLeftCancelCF (n:=m.succ-x.val)
        rw [addSub (Nat.sub_le _ _),Nat.add_comm (m.succ-x.val) x.val]
        exact (addSub (Nat.le_of_lt x.isLt)).symm
      rw [E]
      exact smallModPACF S _ _ x.isLt

theorem zintNegCF (S:NatSplitCert) (n:Nat) (a:Int) : zint n (-a)=zneg n (zint n a) := by
  cases a with
  | ofNat a => exact zintNegNatCF S n a
  | negSucc a =>
    change zint n (Int.ofNat a.succ)=zneg n (zint n (-(Int.ofNat a.succ)))
    rw [zintNegNatCF S n a.succ,znegInvolCF S]

theorem zminEqNegCF (S:NatSplitCert) (n:Nat) (a b:ZMod n) (h:zmin n a= -zmin n b) : a=zneg n b :=
  (zminCoerceCF S n a).symm.trans ((congrArg (zint n) h).trans ((zintNegCF S n (zmin n b)).trans (congrArg (zneg n) (zminCoerceCF S n b))))

theorem negLtReverseCF (a b:Int) (h:a<b) : -b< -a := by
  have H:=rawLtIff (encode a) (encode b)
  rw [decode_encode,decode_encode] at H
  have G:=rawLtIff (rawNeg (encode b)) (rawNeg (encode a))
  rw [neg_correct _ (decode_encode b),neg_correct _ (decode_encode a)] at G
  exact G.mp (by
    change (encode b).neg+(encode a).pos<(encode b).pos+(encode a).neg
    rw [Nat.add_comm (encode b).neg,Nat.add_comm (encode b).pos]
    exact H.mpr h)

theorem intLeNeLtCF (a b:Int) (h:a≤b) (ne:a≠b) : a<b := by
  have L:=le_iff (encode a) (encode b)
  have E:=eqv_iff (encode a) (encode b)
  have T:=rawLtIff (encode a) (encode b)
  rw [decode_encode,decode_encode] at L E T
  exact T.mp (Nat.lt_of_le_of_ne (L.mpr h) (fun e=>ne (E.mp e)))

theorem intNegTwiceCF (a:Int) : (-a)*2= -(a*2) := by
  cases a with
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

theorem intNegNegCF (a:Int) : -(-a)=a := by
  cases a with
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

theorem intLeFromLtCF (a b:Int) (h:a<b) : a≤b := by
  have T:=rawLtIff (encode a) (encode b)
  have L:=le_iff (encode a) (encode b)
  rw [decode_encode,decode_encode] at T L
  exact L.mp (Nat.le_of_lt (T.mpr h))

theorem intNegNonHalfCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (a:ZMod n) (h:2*a.val≠n) :
    zmin n (zneg n a)= -zmin n a := by
  cases n with
  | zero => rfl
  | succ m =>
    have hn:m.succ≠0:=Nat.noConfusion
    have R:=zminRangeCF B m.succ hn a
    have hne:zmin m.succ a*2≠(m.succ:Int) := fun e=>h ((zminDoubleEqCF B m.succ a).mp e)
    have lt:=intLeNeLtCF _ _ R.2 hne
    apply (zminSpecCF S B m.succ hn _ _).mpr
    constructor
    · exact ((zintNegCF S m.succ (zmin m.succ a)).trans (congrArg (zneg m.succ) (zminCoerceCF S m.succ a))).symm
    · rw [intNegTwiceCF]
      have L:=negLtReverseCF _ _ lt
      have U:=negLtReverseCF _ _ R.1
      rw [intNegNegCF] at U
      exact ⟨L,intLeFromLtCF _ _ U⟩

theorem znegHalfCF (S:NatSplitCert) (n:Nat) (a:ZMod n) (h:2*a.val=n) : zneg n a=a := by
  cases n with
  | zero =>
    cases a with
    | ofNat a =>
      have E:2*a=0:=h
      rw [natDoubleCF] at E
      cases a with
      | zero => rfl
      | succ a => cases E
    | negSucc a =>
      have E:2*a.succ=0:=h
      rw [natDoubleCF] at E
      cases E
  | succ m =>
    apply finEqCF
    change (m.succ-a.val)%m.succ=a.val
    have E:m.succ-a.val=a.val:=by
      apply addLeftCancelCF (n:=a.val)
      rw [show a.val+(m.succ-a.val)=m.succ from addSub (Nat.le_of_lt a.isLt)]
      exact ((natDoubleCF a.val).symm.trans h).symm
    rw [E]
    exact smallModPACF S _ _ a.isLt

theorem intNatAbsNegCF (a:Int) : (-a).natAbs=a.natAbs := by
  cases a with
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

theorem zminAbsNegCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (a:ZMod n) :
    (zmin n (zneg n a)).natAbs=(zmin n a).natAbs := by
  cases Nat.decEq (2*a.val) n with
  | isTrue h => rw [znegHalfCF S n a h]
  | isFalse h => rw [intNegNonHalfCF S B n a h,intNatAbsNegCF]

theorem intNatAbsEqSignCF (a b:Int) : a.natAbs=b.natAbs → a=b ∨ a= -b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact fun h=>Or.inl (congrArg Int.ofNat h)
    | negSucc b => exact fun h=>Or.inr (congrArg Int.ofNat h)
  | negSucc a =>
    cases b with
    | ofNat b => exact fun h=>Or.inr (congrArg (fun x:Nat=> -(Int.ofNat x)) h)
    | negSucc b => exact fun h=>Or.inl (congrArg Int.negSucc (Nat.succ.inj h))

theorem zminAbsEqSignCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (a b:ZMod n) :
    (zmin n a).natAbs=(zmin n b).natAbs ↔ a=b ∨ a=zneg n b := by
  constructor
  · intro h
    cases intNatAbsEqSignCF _ _ h with
    | inl e => exact Or.inl (zminInjectiveCF S n e)
    | inr e => exact Or.inr (zminEqNegCF S n a b e)
  · intro h
    cases h with
    | inl e => rw [e]
    | inr e => rw [e];exact zminAbsNegCF S B n b

def iabsCF (a:Int) : Int := if a≤ -a then -a else a

theorem intNotLeOfLtCF (a b:Int) (h:a<b) : ¬ b≤a := by
  have T:=rawLtIff (encode a) (encode b)
  have L:=le_iff (encode b) (encode a)
  rw [decode_encode,decode_encode] at T L
  intro e
  have lt:=T.mpr h
  have le:=L.mpr e
  change (encode b).pos+(encode a).neg≤(encode b).neg+(encode a).pos at le
  rw [Nat.add_comm (encode b).pos,Nat.add_comm (encode b).neg] at le
  exact Nat.not_lt_of_ge le lt

theorem iabsNatAbsCF (a:Int) : iabsCF a=Int.ofNat a.natAbs := by
  cases a with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a =>
      unfold iabsCF
      have H:¬(Int.ofNat a.succ)≤ -(Int.ofNat a.succ):=intNotLeOfLtCF _ _ (negVsNatLtCF _ _ (Nat.succ_pos a))
      rw [if_neg H];rfl
  | negSucc a =>
    unfold iabsCF
    have H:Int.negSucc a≤ -(Int.negSucc a):=negVsNatLeCF a.succ a.succ
    rw [if_pos H];rfl

theorem zminAbsEqCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (a b:ZMod n) :
    iabsCF (zmin n a)=iabsCF (zmin n b) ↔ a=b ∨ a=zneg n b := by
  rw [iabsNatAbsCF,iabsNatAbsCF]
  constructor
  · intro h
    exact (zminAbsEqSignCF S B n a b).mp (Int.ofNat.inj h)
  · intro h
    exact congrArg Int.ofNat ((zminAbsEqSignCF S B n a b).mpr h)

theorem zintAddCF (S:NatSplitCert) (n:Nat) (a b:Int) :
    zint n (a+b)=zadd n (zint n a) (zint n b) := by
  have e1 : Int.ModEq (n:Int) a (zout n (zint n a)) :=
    (signedCastEqCF S n _ _).mp (castRightInverseCF S n (zint n a)).symm
  have e2 : Int.ModEq (n:Int) b (zout n (zint n b)) :=
    (signedCastEqCF S n _ _).mp (castRightInverseCF S n (zint n b)).symm
  have E:=modeq_auto_int_modeq_add (n:Int) a (zout n (zint n a)) b (zout n (zint n b)) e1 e2
  apply ((signedCastEqCF S n _ _).mpr E).trans
  apply zoutInjectiveCF
  exact (signedCastOutCF S n _).trans (castAddRealizeCF S n (zint n a) (zint n b)).symm

theorem zminLowerBoundCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (hn:n≠0) (a:ZMod n) (y:Int)
    (e:zint n y=a) : (zmin n a).natAbs≤y.natAbs := by
  by_cases h:(zmin n a).natAbs≤y.natAbs
  · exact h
  · have lt:=Nat.lt_of_not_ge h
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ m =>
      have L:=zminAbsBoundCF B m.succ hn a
      have U:= (halfBoundsCF B m.succ (zmin m.succ a).natAbs (Nat.succ_pos m)
        (Nat.le_trans L (Nat.le_of_lt (Peanlib.ScopeListSum.digitDecrease (Nat.le_refl 2) (Nat.succ_pos m))))).1 L
      have T:2*y.natAbs<m.succ:= Nat.lt_of_lt_of_le (by
        rw [natDoubleCF,natDoubleCF];exact Nat.add_lt_add lt lt) U.2
      have R:-(m.succ:Int)<y*2 ∧ y*2≤(m.succ:Int):=by
        cases y with
        | ofNat k =>
          change -(m.succ:Int)<Int.ofNat (k*2) ∧ Int.ofNat (k*2)≤(m.succ:Int)
          exact ⟨negVsNatLtCF _ _ (Nat.succ_pos m),(intNatLeCF _ _).mpr (Nat.le_of_lt ((Nat.mul_comm k 2).trans_lt T))⟩
        | negSucc k =>
          have E:Int.negSucc k= -(Int.ofNat k.succ):=rfl
          rw [E,negNatMulTwoCF]
          exact ⟨(negNatLtCF _ _).mpr ((Nat.mul_comm k.succ 2).trans_lt T),negVsNatLeCF _ _⟩
      have K: zmin m.succ a=y:= (zminSpecCF S B m.succ hn a y).mpr ⟨e.symm,R⟩
      rw [K] at lt
      exact False.elim (Nat.lt_irrefl _ lt)

theorem zminSumBoundCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (a b:ZMod n) :
    (zmin n (zadd n a b)).natAbs≤(zmin n a+zmin n b).natAbs := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ m =>
    apply zminLowerBoundCF S B m.succ Nat.noConfusion
    rw [zintAddCF S,zminCoerceCF S,zminCoerceCF S]

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zminLowerBoundCF
#print axioms Peanlib.ZModInt.zintAddCF
#print axioms Peanlib.ZModInt.zminSumBoundCF
#print axioms Peanlib.ZModInt.zminAbsEqCF
#print axioms Peanlib.ZModInt.znegHalfCF
#print axioms Peanlib.ZModInt.zminAbsNegCF
#print axioms Peanlib.ZModInt.zminAbsEqSignCF
#print axioms Peanlib.ZModInt.intNegNonHalfCF
#print axioms Peanlib.ZModInt.zminEqNegCF
#print axioms Peanlib.ZModInt.zintNegNatCF
#print axioms Peanlib.ZModInt.znegInvolCF
#print axioms Peanlib.ZModInt.zintNegCF
#print axioms Peanlib.ZModInt.zminPosAnyPACF
#print axioms Peanlib.ZModInt.valEqIteMinPACF
#print axioms Peanlib.ZModInt.zminPosAnyCF
#print axioms Peanlib.ZModInt.zminDoubleEqCF
#print axioms Peanlib.ZModInt.zminSpecCF
#print axioms Peanlib.ZModInt.natLeTwiceCF
#print axioms Peanlib.ZModInt.natHalfOfTwiceCF
#print axioms Peanlib.ZModInt.complementHalfCF
#print axioms Peanlib.ZModInt.zminRangeInverseCF
#print axioms Peanlib.ZModInt.modSelfPACF
#print axioms Peanlib.ZModExtBridge.zneg
#print axioms Peanlib.ZModInt.zint

#print axioms Peanlib.ZModInt.negLtReverseCF
#print axioms Peanlib.ZModInt.intLeNeLtCF
#print axioms Peanlib.ZModInt.intNegTwiceCF
#print axioms Peanlib.ZModInt.intNegNegCF
