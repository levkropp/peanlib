import PowerBridge
import SentinelExtendedBridge
import GraphHost
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.Compare

def AddStrictCert : Prop := ∀ a b c d:Nat,nle a b→nle c.succ d→nle (a+c).succ (b+d)
def SubBoundCert : Prop := ∀ a b c t:Nat,nle (a+b) c→a+t=c→nle b t
def SubCancelCert : Prop := ∀ a b u v:Nat,b+u=a→u+v=a→v=b
def MulStrictCert : Prop := ∀ a x y:Nat,nle x.succ y→nle (a.succ*x).succ (a.succ*y)
def MulLeCert : Prop := ∀ a x y:Nat,nPair (nle (a.succ*x) (a.succ*y)→nle x y) (nle x y→nle (a.succ*x) (a.succ*y))
def SelfMulCert : Prop := ∀ a x:Nat,nle x (x*a.succ)
def AddCancelCert : Prop := ∀ a x y:Nat,nPair (a+x=a+y→x=y) (x=y→a+x=a+y)

theorem natAddStrictCF (H:AddStrictCert) (a b c d:Nat) (hab:a≤b) (hcd:c<d) : a+c<b+d :=
  (nltIff _ _).mp (H a b c d ((nleIff _ _).mpr hab) ((nltIff _ _).mpr hcd))

theorem natSubBoundCF (H:SubBoundCert) (a b c:Nat) (h:a+b≤c) : b≤c-a :=
  (nleIff _ _).mp (H a b c (c-a) ((nleIff _ _).mpr h) (Peanlib.Compare.addSub (Nat.le_trans (Nat.le_add_right a b) h)))

theorem natMulStrictCF (H:MulStrictCert) (a x y:Nat) (h:x<y) : a.succ*x<a.succ*y :=
  (nltIff _ _).mp (H a x y ((nltIff _ _).mpr h))

theorem natMulLeCF (H:MulLeCert) (a x y:Nat) : a.succ*x≤a.succ*y↔x≤y :=
  (nBiIff (nleIff _ _) (nleIff _ _)).mp (H a x y)

theorem natAddCancelCF (H:AddCancelCert) (a x y:Nat) : a+x=a+y↔x=y :=
  (nBiIff Iff.rfl Iff.rfl).mp (H a x y)

def ezero : ENat := (0:Nat)
def eone : ENat := (1:Nat)
def etop : ENat := none

theorem eLeTop (a:ENat) : a≤etop := by
  change WithBot.LE (α:=OrderDual Nat) none a
  exact @WithBot.LE.bot_le (OrderDual Nat) _ a

theorem eTopNotLt (a:ENat) : ¬etop<a := by intro h;cases h

theorem eTopNotLeNat (a:Nat) : ¬etop≤(a:ENat) := by intro h;cases h

theorem eNatLtTop (a:Nat) : (a:ENat)<etop := by
  change WithBot.LT (α:=OrderDual Nat) none (some a)
  exact @WithBot.LT.bot_lt (OrderDual Nat) _ a

theorem eNatNeTop (a:Nat) : (a:ENat)≠etop := fun h=>Nat.noConfusion (show a.succ=0 from congrArg code h)

theorem eTopNeNat (a:Nat) : etop≠(a:ENat) := fun h=>eNatNeTop a h.symm

theorem eAddComm (a b:ENat) : a+b=b+a := by
  cases a using ENat.recTopCoe with
  | top => cases b using ENat.recTopCoe <;> rfl
  | coe a =>
    cases b using ENat.recTopCoe with
    | top=>rfl
    | coe b=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.add_comm _ _)

theorem eAddZeroLeft (a:ENat) : ezero+a=a := by
  cases a using ENat.recTopCoe with
  | top=>rfl
  | coe a=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.zero_add a)

theorem eAddStrictMixedCF (H:AddStrictCert) (a b c d:ENat) (ha:a≠etop) (hab:a≤b) (hcd:c<d) : a+c<b+d := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ha rfl)
  | coe a=>
    cases c using ENat.recTopCoe with
    | top=>exact False.elim (eTopNotLt d hcd)
    | coe c=>
      cases b using ENat.recTopCoe with
      | top=>exact eNatLtTop (a+c)
      | coe b=>
        cases d using ENat.recTopCoe with
        | top=>exact eNatLtTop (a+c)
        | coe d=>exact (castLT _ _).mpr (natAddStrictCF H a b c d ((castLE _ _).mp hab) ((castLT _ _).mp hcd))

theorem eAddStrictOtherCF (H:AddStrictCert) (a b c d:ENat) (hc:c≠etop) (hab:a<b) (hcd:c≤d) : a+c<b+d := by
  rw [eAddComm a c,eAddComm b d]
  exact eAddStrictMixedCF H c d a b hc hcd hab

theorem eAddStrictBothCF (H:AddStrictCert) (a b c d:ENat) (hab:a<b) (hcd:c<d) : a+c<b+d := by
  have ha:a≠etop:=fun e=>eTopNotLt b (e ▸ hab)
  have h:a≤b:=by
    cases a using ENat.recTopCoe with
    | top=>exact False.elim (ha rfl)
    | coe a=>
      cases b using ENat.recTopCoe with
      | top=>exact eLeTop _
      | coe b=>exact (castLE _ _).mpr (Nat.le_of_lt ((castLT _ _).mp hab))
  exact eAddStrictMixedCF H a b c d ha h hcd

theorem eSubBoundCF (H:SubBoundCert) (a b c:ENat) (ha:a≠etop) (h:a+b≤c) : b≤c-a := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ha rfl)
  | coe a=>
    cases c using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe c=>
      cases b using ENat.recTopCoe with
      | top=>exact False.elim (eTopNotLeNat c h)
      | coe b=>exact (castLE _ _).mpr (natSubBoundCF H a b c ((castLE _ _).mp h))

theorem eSubBoundRightCF (H:SubBoundCert) (a b c:ENat) (hb:b≠etop) (h:a+b≤c) : a≤c-b :=
  eSubBoundCF H b a c hb (eAddComm b a ▸ h)

theorem eCancelLeCF (H:SubBoundCert) (a b c:ENat) (ha:a≠etop) (h:a+b≤a+c) : b≤c := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ha rfl)
  | coe a=>
    cases c using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe c=>
      cases b using ENat.recTopCoe with
      | top=>exact False.elim (eTopNotLeNat (a+c) h)
      | coe b=>
        exact (castLE _ _).mpr ((nleIff _ _).mp (H a b (a+c) c ((nleIff _ _).mpr ((castLE _ _).mp h)) rfl))

theorem eSubCancelCF (H:SubCancelCert) (a b:ENat) (ha:a≠etop) (h:b≤a) : a-(a-b)=b := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ha rfl)
  | coe a=>
    cases b using ENat.recTopCoe with
    | top=>exact False.elim (eTopNotLeNat a h)
    | coe b=>
      have L:= (castLE b a).mp h
      have E:=H a b (a-b) (a-(a-b)) (Peanlib.Compare.addSub L) (Peanlib.Compare.addSub (Nat.sub_le a b))
      exact congrArg (fun n:Nat=>(n:ENat)) E

theorem eLtAddLeftCF (H:AddStrictCert) (n k:ENat) (hn:n≠etop) (hk:ezero<k) : n<k+n := by
  have L: n≤n:=by
    cases n using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe n=>exact (castLE _ _).mpr (Nat.le_refl _)
  have E:=eAddStrictOtherCF H ezero k n n hn hk L
  rw [eAddZeroLeft] at E
  exact E

theorem eAddInjectCF (H:AddCancelCert) (n a b:ENat) (hn:n≠etop) (h:n+a=n+b) : a=b := by
  cases n using ENat.recTopCoe with
  | top=>exact False.elim (hn rfl)
  | coe n=>
    cases a using ENat.recTopCoe with
    | top=>
      cases b using ENat.recTopCoe with
      | top=>rfl
      | coe b=>exact False.elim (eTopNeNat (n+b) h)
    | coe a=>
      cases b using ENat.recTopCoe with
      | top=>exact False.elim (eNatNeTop (n+a) h)
      | coe b=>
        have E:n+a=n+b:=Option.some.inj h
        exact congrArg (fun x:Nat=>(x:ENat)) ((natAddCancelCF H n a b).mp E)

theorem eAddInjectRightCF (H:AddCancelCert) (n a b:ENat) (hn:n≠etop) (h:a+n=b+n) : a=b :=
  eAddInjectCF H n a b hn ((eAddComm n a).trans (h.trans (eAddComm b n)))

theorem eMulComm (a b:ENat) : emul a b=emul b a := by
  cases a using ENat.recTopCoe with
  | top=>cases b using ENat.recTopCoe <;> rfl
  | coe a=>
    cases b using ENat.recTopCoe with
    | top=>rfl
    | coe b=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.mul_comm _ _)

theorem eMulStrictCF (H:MulStrictCert) (a x y:ENat) (ha:a≠ezero) (ht:a≠etop) (h:x<y) : emul a x<emul a y := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ht rfl)
  | coe a=>
    cases a with
    | zero=>exact False.elim (ha rfl)
    | succ a=>
      cases x using ENat.recTopCoe with
      | top=>exact False.elim (eTopNotLt y h)
      | coe x=>
        cases y using ENat.recTopCoe with
        | top=>exact eNatLtTop _
        | coe y=>exact (castLT _ _).mpr (natMulStrictCF H a x y ((castLT _ _).mp h))

theorem eMulStrictRightCF (H:MulStrictCert) (a x y:ENat) (ha:a≠ezero) (ht:a≠etop) (h:x<y) : emul x a<emul y a := by
  rw [eMulComm x a,eMulComm y a]
  exact eMulStrictCF H a x y ha ht h

theorem eMulLeCF (H:MulLeCert) (a x y:ENat) (ha:a≠ezero) (ht:a≠etop) : emul a x≤emul a y↔x≤y := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (ht rfl)
  | coe a=>
    cases a with
    | zero=>exact False.elim (ha rfl)
    | succ a=>
      cases x using ENat.recTopCoe with
      | top=>
        cases y using ENat.recTopCoe with
        | top=>exact Iff.rfl
        | coe y=>exact ⟨fun h=>False.elim (eTopNotLeNat _ h),fun h=>False.elim (eTopNotLeNat y h)⟩
      | coe x=>
        cases y using ENat.recTopCoe with
        | top=>exact ⟨fun _=>eLeTop _,fun _=>eLeTop _⟩
        | coe y=>exact (castLE _ _).trans ((natMulLeCF H a x y).trans (castLE _ _).symm)

theorem eMulLeRightCF (H:MulLeCert) (a x y:ENat) (ha:a≠ezero) (ht:a≠etop) : emul x a≤emul y a↔x≤y := by
  rw [eMulComm x a,eMulComm y a]
  exact eMulLeCF H a x y ha ht

theorem eSelfMulCF (H:SelfMulCert) (a c:ENat) (hc:c≠ezero) : a≤emul a c := by
  cases c using ENat.recTopCoe with
  | top=>
    cases a using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe a=>
      cases a with
      | zero=>exact (castLE _ _).mpr (Nat.le_refl _)
      | succ a=>exact eLeTop _
  | coe c=>
    cases c with
    | zero=>exact False.elim (hc rfl)
    | succ c=>
      cases a using ENat.recTopCoe with
      | top=>exact eLeTop _
      | coe a=>exact (castLE _ _).mpr ((nleIff _ _).mp (H c a))

theorem eSelfMulLeftCF (H:SelfMulCert) (a c:ENat) (hc:c≠ezero) : a≤emul c a := by
  rw [eMulComm c a];exact eSelfMulCF H a c hc

theorem eCancelClassCF (H:SubBoundCert) (a:ENat) (ha:a≠etop) : AddLECancellable a :=
  fun b c h=>eCancelLeCF H a b c ha h

theorem eCancelClassLtCF (H:SubBoundCert) (a:ENat) (ha:a<etop) : AddLECancellable a :=
  eCancelClassCF H a (fun e=>eTopNotLt etop (e ▸ ha))

theorem eCancelClassNatCF (H:SubBoundCert) (a:Nat) : AddLECancellable (a:ENat) :=
  eCancelClassCF H _ (eNatNeTop a)

theorem eLeSubOneCF (H:SubBoundCert) (a b:ENat) (h:a<b) : a≤b-eone := by
  cases b using ENat.recTopCoe with
  | top=>exact eLeTop _
  | coe b=>
    cases a using ENat.recTopCoe with
    | top=>exact False.elim (eTopNotLt _ h)
    | coe a=>
      have L:a+1≤b:= (castLT a b).mp h
      have E:1+a≤b:= (Nat.add_comm a 1) ▸ L
      exact (castLE a (b-1)).mpr (natSubBoundCF H 1 a b E)

theorem eMulLeMonoRightCF (H:MulLeCert) (a x y:ENat) (h:x≤y) (ha:a≠ezero) (ht:a≠etop) : emul x a≤emul y a :=
  (eMulLeRightCF H a x y ha ht).mpr h

end Peanlib.ENatConcrete
#print axioms Peanlib.ENatConcrete.eCancelClassCF
#print axioms Peanlib.ENatConcrete.eCancelClassLtCF
#print axioms Peanlib.ENatConcrete.eCancelClassNatCF
#print axioms Peanlib.ENatConcrete.eLeSubOneCF
#print axioms Peanlib.ENatConcrete.eMulLeMonoRightCF
#print axioms Peanlib.ENatConcrete.eAddStrictMixedCF
#print axioms Peanlib.ENatConcrete.eAddStrictOtherCF
#print axioms Peanlib.ENatConcrete.eAddStrictBothCF
#print axioms Peanlib.ENatConcrete.eSubBoundCF
#print axioms Peanlib.ENatConcrete.eSubBoundRightCF
#print axioms Peanlib.ENatConcrete.eCancelLeCF
#print axioms Peanlib.ENatConcrete.eSubCancelCF
#print axioms Peanlib.ENatConcrete.eLtAddLeftCF
#print axioms Peanlib.ENatConcrete.eAddInjectCF
#print axioms Peanlib.ENatConcrete.eAddInjectRightCF
#print axioms Peanlib.ENatConcrete.eMulStrictCF
#print axioms Peanlib.ENatConcrete.eMulStrictRightCF
#print axioms Peanlib.ENatConcrete.eMulLeCF
#print axioms Peanlib.ENatConcrete.eMulLeRightCF
#print axioms Peanlib.ENatConcrete.eSelfMulCF
#print axioms Peanlib.ENatConcrete.eSelfMulLeftCF
