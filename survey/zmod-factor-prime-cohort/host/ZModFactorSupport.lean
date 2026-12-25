import ZModXgcdSupport
import Mathlib.Data.ZMod.Factorial
namespace Peanlib.ZModInt
open Peanlib.FinSigned Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem zcastMulCF (S:NatSplitCert) (n a b:Nat) :
    zcast n (a*b)=zmul n (zcast n a) (zcast n b) := by
  rw [←signedCastNatCF n a,←signedCastNatCF n b,←zintMulCF S]
  exact (signedCastNatCF n (a*b)).symm

theorem zcastOneCF (n:Nat) : zcast n 1=zone n :=
  (signedCastNatCF n 1).symm.trans (zintOneCF n)

theorem zcastSubNegCF (S:NatSplitCert) (n a:Nat) (h:a≤n) :
    zcast n (n-a)=zneg n (zcast n a) := by
  have E:=liftedSubCF n 0 a h
  rw [Nat.add_zero] at E
  have F:zint n (Int.ofNat (n-a))=zint n (0-(a:Int)+(n:Int)):=congrArg (zint n) E
  rw [zintAddCF S,show zint n (n:Int)=zcast n n from signedCastNatCF n n,zcastSelfCF S,zaddZeroCF S] at F
  -- 0 - a is definitionally negative on concrete Nat constructors.
  have G:0-(a:Int)= -(a:Int):=by cases a <;> rfl
  rw [G,zintNegCF S,show zint n (a:Int)=zcast n a from signedCastNatCF n a] at F
  exact (signedCastNatCF _ _).symm.trans F

theorem znegOneMulCF (S:NatSplitCert) (n a:Nat) :
    zmul n (zneg n (zone n)) (zcast n a)=zneg n (zcast n a) := by
  rw [←zintOneCF n,←zintNegCF S,←signedCastNatCF n a,←zintMulCF S,←zintNegCF S]
  have E:(-(1:Int))*(a:Int)= -(a:Int):=by
    change Int.negOfNat (1*a)= -(Int.ofNat a)
    rw [Nat.one_mul];rfl
  exact congrArg (zint n) E

theorem zmodDescFactCF (S:NatSplitCert) (p n:Nat) (h:n≤p) :
    zcast p (Nat.descFactorial (p-1) n)=zmul p (zpow p n (zneg p (zone p))) (zcast p (Nat.factorial n)) := by
  induction n with
  | zero =>
    change zcast p 1=zmul p (zpow p 0 (zneg p (zone p))) (zcast p 1)
    rw [zpowZeroCF,zoneMulCF S]
  | succ n ih =>
    have hp:n≤p:=Nat.le_trans (Nat.le_succ n) h
    have D:p-1-n=p-n.succ:=by
      cases p with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ p =>
        change p.succ-1-n=p.succ-n.succ
        rw [Nat.succ_sub_succ,Nat.sub_zero,Nat.succ_sub_succ]
    change zcast p ((p-1-n)*Nat.descFactorial (p-1) n)=zmul p (zpow p n.succ (zneg p (zone p))) (zcast p (n.succ*Nat.factorial n))
    rw [zcastMulCF S,zcastMulCF S,ih hp,D,zcastSubNegCF S _ _ h,zpowSuccCF]
    rw [←znegOneMulCF S]
    -- (A*B)*(C*D) = (C*A)*(B*D), using constructive assoc/comm.
    let A:=zneg p (zone p);let B:=zcast p n.succ
    let C:=zpow p n A;let Dd:=zcast p (Nat.factorial n)
    change zmul p (zmul p A B) (zmul p C Dd)=zmul p (zmul p C A) (zmul p B Dd)
    calc
      _ = zmul p A (zmul p B (zmul p C Dd)) := zmulAssocCF S p _ _ _
      _ = zmul p A (zmul p C (zmul p B Dd)) := congrArg (zmul p A) ((zmulAssocCF S p B C Dd).symm.trans ((congrArg (fun x=>zmul p x Dd) (zmulCommCF p B C)).trans (zmulAssocCF S p C B Dd)))
      _ = zmul p (zmul p A C) (zmul p B Dd) := (zmulAssocCF S p _ _ _).symm
      _ = _ := congrArg (fun x=>zmul p x (zmul p B Dd)) (zmulCommCF p A C)

theorem zvalUnitZeroCF (S:NatSplitCert) (C:XgcdStepCert) (a:ZMod 0) :
    zunit 0 a↔a.val=1 := by
  have E:=zunitGcdCF S C 0 a
  rw [gcdZeroRightCF] at E
  exact E

theorem zunitNatZeroCF (S:NatSplitCert) (C:XgcdStepCert) (a:Nat) (h:zunit 0 (zcast 0 a)) : a=1 :=
  (gcdZeroRightCF a).symm.trans ((zunitNatCF S C 0 a).mp h)

theorem zcastValPACF (S:NatSplitCert) (n a:Nat) : (zcast n a).val=a%n := by
  cases n with
  | zero => exact (modZero a).symm
  | succ m =>
    have E:=signedCastValCF S m.succ Nat.noConfusion (Int.ofNat a)
    rw [show zint m.succ (Int.ofNat a)=zcast m.succ a from signedCastNatCF m.succ a] at E
    exact Int.ofNat.inj E

theorem zcastEqZeroDvdCF (S:NatSplitCert) (n a:Nat) : zcast n a=zzero n↔n∣a := by
  constructor
  · intro e
    have E: a%n=0%n:=(natCastEqCF S n a 0).mp (e.trans (zcastZeroCF' n).symm)
    exact (dvdMod n a).mpr (E.trans ((dvdMod n 0).mp (dvdToZero n)))
  · intro h
    exact ((natCastEqCF S n a 0).mpr (((dvdMod n a).mp h).trans ((dvdMod n 0).mp (dvdToZero n)).symm)).trans (zcastZeroCF' n)

theorem primeDvdMulXCF (S:NatSplitCert) (C:XgcdStepCert) (p a b:Nat) (hp:znatPrime p) (h:p∣a*b) :
    p∣a∨p∣b := by
  cases Nat.decEq (a%p) 0 with
  | isTrue e => exact Or.inl ((dvdMod p a).mpr e)
  | isFalse e =>
    right
    have H:Nat.gcd a p=1:=by
      cases Nat.decEq (Nat.gcd a p) 1 with
      | isTrue G => exact G
      | isFalse G => exact False.elim (e ((dvdMod p a).mp ((primeGcdDvdCF p a hp).mpr G)))
    have U:zunit p (zcast p a):=(zunitNatCF S C p a).mpr H
    have E:zmul p (zcast p a) (zcast p b)=zzero p:=(zcastMulCF S p a b).symm.trans ((zcastEqZeroDvdCF S p _).mpr h)
    have F:=congrArg (zmul p (zinv p (zcast p a))) E
    rw [←zmulAssocCF S,zinvMulUnitCF S C _ _ U,zoneMulCF S,zmulZeroCF S] at F
    exact (zcastEqZeroDvdCF S p b).mp F

theorem primePowDivisorCF (S:NatSplitCert) (C:XgcdStepCert) (p d a:Nat) (hp:znatPrime p)
    (h:a∣Nat.pow p d) (ha:a≠1) : p∣a := by
  induction d with
  | zero =>
    obtain ⟨k,e⟩:=h
    have F:a*k=1:=e.symm
    have U:znatUnit a:=⟨⟨a,k,F,(Nat.mul_comm _ _).trans F⟩,rfl⟩
    exact False.elim (ha ((znatUnitOneCF _).mp U))
  | succ d ih =>
    obtain ⟨k,e⟩:=h
    have D:p∣a*k:=⟨Nat.pow p d,e.symm.trans (Nat.mul_comm _ _)⟩
    cases primeDvdMulXCF S C p a k hp D with
    | inl r => exact r
    | inr r =>
      obtain ⟨q,F⟩:=r
      have G:p*Nat.pow p d=p*(a*q):=
        (Nat.mul_comm _ _).trans (e.trans ((congrArg (fun x=>a*x) F).trans ((Peanlib.Compare.mulAssoc _ _ _).symm.trans ((congrArg (fun x=>x*q) (Nat.mul_comm a p)).trans (Peanlib.Compare.mulAssoc _ _ _)))))
      exact ih ⟨q,mulCancel (Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF p hp)) G⟩

theorem zunitPrimePowerCF (S:NatSplitCert) (C:XgcdStepCert) (p d a:Nat) (hp:znatPrime p) (hd:0<d) :
    zunit (Nat.pow p d) (zcast (Nat.pow p d) a)↔¬p∣a := by
  constructor
  · intro h e
    have G:=gcdGreatest a (Nat.pow p d)
    have D:p∣Nat.pow p d:=by cases d with
      | zero => exact False.elim (Nat.not_lt_zero _ hd)
      | succ d => exact ⟨Nat.pow p d,Nat.mul_comm _ _⟩
    have F: p∣Nat.gcd a (Nat.pow p d):=G.2.2 p e D
    rw [(zunitNatCF S C _ _).mp h] at F
    exact Nat.not_lt_of_ge (dvdSmaller F (fun e=>Nat.noConfusion e)) (znatPrimeLowerCF p hp)
  · intro h
    apply (zunitNatCF S C _ _).mpr
    cases Nat.decEq (Nat.gcd a (Nat.pow p d)) 1 with
    | isTrue e => exact e
    | isFalse e =>
      have G:=gcdGreatest a (Nat.pow p d)
      exact False.elim (h (dvdComposes (primePowDivisorCF S C p d _ hp G.2.1 e) G.1))

theorem primeDvdMulIffXCF (S:NatSplitCert) (C:XgcdStepCert) (p a b:Nat) (hp:znatPrime p) :
    p∣a*b↔p∣a∨p∣b := by
  constructor
  · exact primeDvdMulXCF S C p a b hp
  · intro h
    cases h with
    | inl h =>
      exact dvdComposes h ⟨b,rfl⟩
    | inr h =>
      exact dvdComposes h ⟨a,Nat.mul_comm _ _⟩

theorem primeCoprimeIffXCF (S:NatSplitCert) (C:XgcdStepCert) (p n:Nat) (hp:znatPrime p) :
    Nat.gcd p n=1↔¬p∣n :=
  (zunitNatCF S C n p).symm.trans (zmodPrimeUnitCF S C n p hp)

theorem natDvdPrimePowXCF (S:NatSplitCert) (C:XgcdStepCert) (p m i:Nat) (hp:znatPrime p) :
    i∣Nat.pow p m↔∃ k:Nat,k≤m∧i=Nat.pow p k := by
  constructor
  · intro h
    induction m generalizing i with
    | zero =>
      obtain ⟨q,e⟩:=h
      have E:i*q=1:=e.symm
      have U:znatUnit i:=⟨⟨i,q,E,(Nat.mul_comm _ _).trans E⟩,rfl⟩
      exact ⟨0,Nat.le_refl _, (znatUnitOneCF i).mp U⟩
    | succ m ih =>
      cases Nat.decEq i 1 with
      | isTrue e=>exact ⟨0,Nat.zero_le _,e⟩
      | isFalse ne =>
        obtain ⟨d,D⟩:=primePowDivisorCF S C p m.succ i hp h ne
        obtain ⟨q,E⟩:=h
        have G:p*Nat.pow p m=p*(d*q):=
          (Nat.mul_comm _ _).trans (E.trans ((congrArg (fun x=>x*q) D).trans (Peanlib.Compare.mulAssoc _ _ _)))
        have K:Nat.pow p m=d*q:=mulCancel (Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF p hp)) G
        obtain ⟨k,hle,eq⟩:=ih d ⟨q,K⟩
        exact ⟨k.succ,Nat.succ_le_succ hle,D.trans ((congrArg (p*·) eq).trans (Nat.mul_comm _ _))⟩
  · rintro ⟨k,hk,e⟩
    obtain ⟨d,D⟩:=Nat.le.dest hk
    exact ⟨Nat.pow p d,D.symm ▸ ((natPowAddCF p k d).trans (congrArg (fun x=>x*Nat.pow p d) e.symm))⟩

theorem primeDvdMulDistinctXCF (S:NatSplitCert) (C:XgcdStepCert) (p q n:Nat)
    (h:p≠q) (hp:znatPrime p) (hq:znatPrime q) (h1:p∣n) (h2:q∣n) : p*q∣n := by
  obtain ⟨k,E⟩:=h1
  have H:q∣p*k:=E ▸ h2
  cases primeDvdMulXCF S C q p k hq H with
  | inl D =>
    cases primeNatDvdCF p q hp D with
    | inl F=>exact False.elim (hq.not_isUnit ((znatUnitOneCF q).mpr F))
    | inr F=>exact False.elim (h F.symm)
  | inr D =>
    obtain ⟨t,F⟩:=D
    exact ⟨t,E.trans ((congrArg (p*·) F).trans (Peanlib.Compare.mulAssoc _ _ _).symm)⟩

theorem primePowLeastXCF (S:NatSplitCert) (C:XgcdStepCert) (a p k:Nat) (hp:znatPrime p)
    (h:¬a∣Nat.pow p k) (h2:a∣Nat.pow p k.succ) : a=Nat.pow p k.succ := by
  obtain ⟨l,e,eq⟩:=(natDvdPrimePowXCF S C p k.succ a hp).mp h2
  cases Nat.decEq l k.succ with
  | isTrue F=>exact eq.trans (congrArg (Nat.pow p) F)
  | isFalse F=>
    have L:l<k.succ:=Nat.lt_of_le_of_ne e F
    exact False.elim (h ((natDvdPrimePowXCF S C p k a hp).mpr ⟨l,Nat.le_of_lt_succ L,eq⟩))

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.primeDvdMulIffXCF
#print axioms Peanlib.ZModInt.primeCoprimeIffXCF
#print axioms Peanlib.ZModInt.natDvdPrimePowXCF
#print axioms Peanlib.ZModInt.primeDvdMulDistinctXCF
#print axioms Peanlib.ZModInt.primePowLeastXCF
#print axioms Peanlib.ZModInt.zvalUnitZeroCF
#print axioms Peanlib.ZModInt.zunitNatZeroCF
#print axioms Peanlib.ZModInt.zcastValPACF
#print axioms Peanlib.ZModInt.primeDvdMulXCF
#print axioms Peanlib.ZModInt.primePowDivisorCF
#print axioms Peanlib.ZModInt.zunitPrimePowerCF
#print axioms Peanlib.ZModInt.zcastMulCF
#print axioms Peanlib.ZModInt.zcastSubNegCF
#print axioms Peanlib.ZModInt.znegOneMulCF
#print axioms Peanlib.ZModInt.zmodDescFactCF
