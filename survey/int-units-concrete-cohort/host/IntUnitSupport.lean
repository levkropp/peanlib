import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Associated
import ZModXgcdSupport
import IntSqrtSupport
import ENatPowSupport
import AbsDvdSupport
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
namespace Peanlib.IntUnit
open Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedMagnitude Peanlib.IntSqrt
abbrev iu := zunits 0
abbrev iUnit (a:Int) := zunit 0 a
def uVal (u:iu) : Int := zout 0 u.val
def uInvVal (u:iu) : Int := zout 0 u.inv
def uOne : iu := @One.one iu (@Units.instOne _ (zmonoid 0))
def uMul (u v:iu) : iu := @Mul.mul iu (@Units.instMul _ (zmonoid 0)) u v
def uInv (u:iu) : iu := @Inv.inv iu (@Units.instInv _ (zmonoid 0)) u
def uDiv (u v:iu) : iu := uMul u (uInv v)
theorem intUnitMagCF (S:NatSplitCert) (C:XgcdStepCert) (a:Int) : iUnit a↔a.natAbs=1 := by
  have h:=zunitGcdCF S C 0 a
  change iUnit a↔Nat.gcd a.natAbs 0=1 at h
  rw [gcdZeroRightCF] at h
  exact h
theorem intUnitAbsCF (S:NatSplitCert) (C:XgcdStepCert) (a:Int) : iUnit a↔iAbs a=1 := by
  rw [absMagCF]
  exact (intUnitMagCF S C a).trans ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
theorem magOneSignCF (a:Int) (h:a.natAbs=1) : a=1∨a=-1 := by
  cases a with
  | ofNat a=>exact Or.inl (congrArg Int.ofNat h)
  | negSucc a=>
    have e:a=0:=Nat.succ.inj h
    subst a;exact Or.inr rfl
theorem intUnitSignCF (S:NatSplitCert) (C:XgcdStepCert) {a:Int} (h:iUnit a) : a=1∨a=-1 :=
  magOneSignCF a ((intUnitMagCF S C a).mp h)
theorem intUnitSqCF (S:NatSplitCert) (C:XgcdStepCert) {a:Int} (h:iUnit a) : Int.pow a 2=1 := by
  cases intUnitSignCF S C h with
  | inl e=>rw [e];rfl
  | inr e=>rw [e];rfl
theorem unitValSignCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : (uVal u)=1∨(uVal u)=-1 :=
  intUnitSignCF S C ⟨u,rfl⟩
theorem unitMulSelfValCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : (uVal u)*(uVal u)=1 := by
  cases unitValSignCF S C u with
  | inl e=>rw [e];rfl
  | inr e=>rw [e];rfl

theorem unitInvValCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : (uInvVal u)=(uVal u) := by
  have hn:(uVal u)≠0:=by
    intro e
    have h:=unitMulSelfValCF S C u
    rw [e] at h;cases h
  exact intMulCancelLeft hn (u.val_inv.trans (unitMulSelfValCF S C u).symm)
theorem unitExtCF {u v:iu} (h:uVal u=uVal v) : u=v := by
  cases u with | mk a b ab ba =>
  cases v with | mk c d cd dc =>
    have e0:a=c:=h
    subst c
    have hn:(zout 0 a)≠0:=by
      intro e
      have aa:a=zzero 0:=e
      subst a
      have ab0:(0:Int)*zout 0 b=1:=ab
      generalize e:zout 0 b=bv at ab0
      cases bv with
      | ofNat b=>change Int.ofNat (0*b)=1 at ab0;rw [Nat.zero_mul] at ab0;cases ab0
      | negSucc b=>change Int.negOfNat (0*b.succ)=1 at ab0;rw [Nat.zero_mul] at ab0;cases ab0
    have e1:(zout 0 b)=(zout 0 d):=intMulCancelLeft hn (ab.trans cd.symm)
    have e2:b=d:=e1
    subst d
    rfl
theorem onePowSignCF (a:Int) (h:a=1∨a=-1) (n:Nat) : Int.pow a n*Int.pow a n=1 := by
  cases h with
  | inl e=>
    rw [e]
    change Int.ofNat (Nat.pow 1 n)*Int.ofNat (Nat.pow 1 n)=1
    rw [show Nat.pow 1 n=1 from Nat.one_pow _];rfl
  | inr e=>
    rw [e]
    change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))*(if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))=1
    rw [show Nat.pow 1 n=1 from Nat.one_pow _]
    by_cases hn:n%2=0
    · rw [if_pos hn];rfl
    · rw [if_neg hn];rfl
theorem uPowInvCF (u:iu) (n:Nat) : Int.pow (uVal u) n*Int.pow (uInvVal u) n=1 := by
  rw [unitInvValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u]
  exact onePowSignCF _ (unitValSignCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u) n
def uPow (u:iu) (n:Nat) : iu :=
  ⟨Int.pow (uVal u) n,Int.pow (uInvVal u) n,uPowInvCF u n,(intMulCommXCF _ _).trans (uPowInvCF u n)⟩
theorem unitSqCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : uPow u 2=uOne := by
  apply unitExtCF
  change Int.pow (uVal u) 2=1
  exact intUnitSqCF S C ⟨u,rfl⟩
theorem unitMulSelfCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : uMul u u=uOne := by
  apply unitExtCF
  exact unitMulSelfValCF S C u
theorem unitInvSelfCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : uInv u=u := by
  apply unitExtCF
  exact unitInvValCF S C u
theorem unitDivMulCF (S:NatSplitCert) (C:XgcdStepCert) (u v:iu) : uDiv u v=uMul u v := by
  apply unitExtCF
  change (uVal u)*(uInvVal v)=(uVal u)*(uVal v)
  have e:=congrArg uVal (unitInvSelfCF S C v)
  exact congrArg (fun w:Int=>(uVal u)*w) (show (uInvVal v)=(uVal v) from e)
theorem unitPowModCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) (n:Nat) : uPow u n=uPow u (n%2) := by
  apply unitExtCF
  change Int.pow (uVal u) n=Int.pow (uVal u) (n%2)
  cases unitValSignCF S C u with
  | inl e=>
    rw [e]
    change Int.ofNat (Nat.pow 1 n)=Int.ofNat (Nat.pow 1 (n%2))
    rw [show Nat.pow 1 n=1 from Nat.one_pow _,show Nat.pow 1 (n%2)=1 from Nat.one_pow _]
  | inr e=>
    rw [e]
    change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))=
      (if (n%2)%2=0 then Int.ofNat (Nat.pow 1 (n%2)) else Int.negOfNat (Nat.pow 1 (n%2)))
    rw [show Nat.pow 1 n=1 from Nat.one_pow _,show Nat.pow 1 (n%2)=1 from Nat.one_pow _]
    have e: (n%2)%2=n%2:=smallModPACF S _ _ (Nat.mod_lt n (Nat.succ_pos 1))
    rw [e]

def uNegOne : iu := ⟨Int.negSucc 0,Int.negSucc 0,rfl,rfl⟩
def associatedI (a b:Int) : Prop := ∃ u:iu,a*uVal u=b
theorem intMulNegOneCF (a:Int) : a*(-1)=-a := by
  cases a with
  | ofNat a=>
    change Int.negOfNat (a*1)=-Int.ofNat a
    rw [Nat.mul_one]
    cases a <;> rfl
  | negSucc a=>change Int.ofNat (a.succ*1)=Int.ofNat a.succ;rw [Nat.mul_one]
theorem intNatAbsNegCF (a:Int) : (-a).natAbs=a.natAbs := by
  cases a with
  | ofNat a=>cases a <;> rfl
  | negSucc a=>rfl
theorem associatedMagEqCF (S:NatSplitCert) (C:XgcdStepCert) (a b:Int) : a.natAbs=b.natAbs↔associatedI a b := by
  constructor
  · intro h
    cases a with
    | ofNat a=>cases b with
      | ofNat b=>
        have e:a=b:=h
        subst b;exact ⟨uOne,intMulOneCF _⟩
      | negSucc b=>
        have e:a=b.succ:=h
        subst a;exact ⟨uNegOne,intMulNegOneCF _⟩
    | negSucc a=>cases b with
      | ofNat b=>
        have e:b=a.succ:=h.symm
        subst b;exact ⟨uNegOne,intMulNegOneCF _⟩
      | negSucc b=>
        have e:a=b:=Nat.succ.inj h
        subst b;exact ⟨uOne,intMulOneCF _⟩
  · rintro ⟨u,hu⟩
    cases unitValSignCF S C u with
    | inl e=>
      rw [e,intMulOneCF] at hu
      exact congrArg Int.natAbs hu
    | inr e=>
      rw [e,intMulNegOneCF] at hu
      exact (intNatAbsNegCF a).symm.trans (congrArg Int.natAbs hu)
def PowOneCert : Prop := ∀ n:Nat,Peanlib.ENatPow.PowG 1 n 1
theorem negOnePowNonzeroCF (H:PowOneCert) (n:Nat) : Int.pow (-1) n≠0 := by
  have e:Nat.pow 1 n=1:=((Peanlib.ENatPow.powGraph _ _ _).mp (H n)).symm
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))≠0
  rw [e]
  by_cases h:n%2=0
  · rw [if_pos h];intro e;cases e
  · rw [if_neg h];intro e;cases e
theorem intPowSqCF (a:Int) : Int.pow a 2=a*a := by
  cases a with
  | ofNat a=>change Int.ofNat (Nat.pow a 2)=Int.ofNat (a*a);exact congrArg Int.ofNat (congrArg (fun n=>n*a) (Nat.one_mul a))
  | negSucc a=>change Int.ofNat (Nat.pow a.succ 2)=Int.ofNat (a.succ*a.succ);exact congrArg Int.ofNat (congrArg (fun n=>n*a.succ) (Nat.one_mul a.succ))
theorem sqLtFourCF (H:RootLeCert) (R:RootSquareCert) {a:Int} (h:Int.pow a 2<4) (ha:a≠0) : Int.pow a 2=1 := by
  have e:a*a=Int.ofNat (a.natAbs*a.natAbs):=by cases a <;> rfl
  rw [intPowSqCF,e] at h ⊢
  have hlt:(a.natAbs*a.natAbs)<4:=intNatLt.mp h
  have he:¬2≤a.natAbs:=by
    intro hh
    have r:2≤(a.natAbs*a.natAbs).sqrt:=by rw [natRootSquareCF R];exact hh
    exact Nat.not_lt_of_ge ((natRootLeCF H 2 _).mp r) hlt
  have hn:a.natAbs≠0:=fun z=>ha ((natAbsZeroCF a).mp z)
  have eq:a.natAbs=1:=by
    cases hh:a.natAbs with
    | zero=>exact False.elim (hn hh)
    | succ k=>cases k with
      | zero=>rfl
      | succ k=>exact False.elim (he (hh.symm ▸ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
  rw [eq];rfl
theorem sqLeThreeCF (H:RootLeCert) (R:RootSquareCert) {a:Int} (h:Int.pow a 2≤3) (ha:a≠0) : Int.pow a 2=1 := by
  have eq:Int.pow a 2=Int.ofNat (a.natAbs*a.natAbs):=(intPowSqCF a).trans (by cases a <;> rfl)
  rw [eq] at h
  have hle:a.natAbs*a.natAbs≤3:=(castLeAbsCF _ _).mpr h
  have hlt:a.natAbs*a.natAbs<4:=Nat.succ_le_succ hle
  apply sqLtFourCF H R _ ha
  rw [eq]
  exact intNatLt.mpr hlt
end Peanlib.IntUnit
#print axioms Peanlib.IntUnit.iUnit
#print axioms Peanlib.IntUnit.uPow
#print axioms Peanlib.IntUnit.intUnitAbsCF
#print axioms Peanlib.IntUnit.intUnitSqCF
#print axioms Peanlib.IntUnit.unitSqCF
#print axioms Peanlib.IntUnit.unitMulSelfCF
#print axioms Peanlib.IntUnit.unitInvSelfCF
#print axioms Peanlib.IntUnit.unitDivMulCF
#print axioms Peanlib.IntUnit.unitPowModCF

#print axioms Peanlib.IntUnit.uOne
#print axioms Peanlib.IntUnit.uMul
#print axioms Peanlib.IntUnit.uInv
#print axioms Peanlib.IntUnit.uDiv
#print axioms Peanlib.IntUnit.unitValSignCF
#print axioms Peanlib.IntUnit.unitInvValCF
#print axioms Peanlib.IntUnit.unitExtCF
#print axioms Peanlib.IntUnit.onePowSignCF
#print axioms Peanlib.IntUnit.uPowInvCF

#print axioms Peanlib.IntUnit.associatedMagEqCF
#print axioms Peanlib.IntUnit.negOnePowNonzeroCF
#print axioms Peanlib.IntUnit.sqLtFourCF
#print axioms Peanlib.IntUnit.sqLeThreeCF
