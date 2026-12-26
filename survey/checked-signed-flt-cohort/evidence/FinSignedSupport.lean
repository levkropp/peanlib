import ZModMinAbsExtSupport
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinSigned
open Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare

theorem finAddModCF (S:NatSplitCert) (n:Nat) (a b:Fin n) :
    Int.ofNat (a+b).val=(Int.ofNat a.val+Int.ofNat b.val)%(n:Int) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ a.isLt)
  | succ m => exact castAddRealizeCF S m.succ a b

theorem finSubModCF (S:NatSplitCert) (n:Nat) (a b:Fin n) :
    Int.ofNat (a-b).val=(Int.ofNat a.val-Int.ofNat b.val)%(n:Int) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ a.isLt)
  | succ m => exact castSubRealizeCF S m.succ a b

theorem modOnceCF (S:NatSplitCert) (m r:Nat) (hr:r<m) : (m+r)%m=r := by
  have hm:=Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have E:m*((m+r)/m)+(m+r)%m=m*1+r:=(splitNat hm _).trans (by rw [Nat.mul_one])
  exact (((recoverSplit m ((m+r)/m) 1 ((m+r)%m) r).mp (S m ((m+r)/m) 1 ((m+r)%m) r ((nltIff _ _).mpr (Nat.mod_lt _ hm)) ((nltIff _ _).mpr hr))).mp E).2

theorem intSubNatOfLeCF (a b:Nat) (h:b≤a) : Int.ofNat a-Int.ofNat b=Int.ofNat (a-b) := by
    cases b with
    | zero => rfl
    | succ b =>
      change Int.subNatNat a b.succ=Int.ofNat (a-b.succ)
      exact Int.subNatNat_of_sub_eq_zero (subZero h)

theorem finAddIteCF (S:NatSplitCert) (n:Nat) (a b:Fin n) :
    Int.ofNat (a+b).val=if a.val+b.val<n then Int.ofNat a.val+Int.ofNat b.val else Int.ofNat a.val+Int.ofNat b.val-(n:Int) := by
  cases Nat.decLt (a.val+b.val) n with
  | isTrue h =>
    rw [if_pos h,finAddModCF S]
    change Int.ofNat ((a.val+b.val)%n)=Int.ofNat (a.val+b.val)
    exact congrArg Int.ofNat (smallModPACF S _ _ h)
  | isFalse h =>
    rw [if_neg h]
    have hm:n≤a.val+b.val:=Nat.le_of_not_gt h
    have E:n+(a.val+b.val-n)=a.val+b.val:=addSub hm
    have lt:a.val+b.val-n<n:=Nat.lt_of_add_lt_add_left (E.symm ▸ Nat.add_lt_add a.isLt b.isLt)
    change Int.ofNat ((a.val+b.val)%n)=Int.ofNat (a.val+b.val)-Int.ofNat n
    rw [intSubNatOfLeCF _ _ hm]
    exact congrArg Int.ofNat ((congrArg (fun x=>x%n) E.symm).trans (modOnceCF S n _ lt))
-- use residue split for both conditional branches, not Mathlib Fin sub theorems.
theorem finSubIteCF (S:NatSplitCert) (n:Nat) (a b:Fin n) :
    Int.ofNat (a-b).val=if b≤a then Int.ofNat a.val-Int.ofNat b.val else Int.ofNat a.val-Int.ofNat b.val+(n:Int) := by
  cases Nat.decLe b.val a.val with
  | isTrue h =>
    have hba:b≤a:=h
    rw [if_pos hba]
    have E:(n-b.val)+a.val=n+(a.val-b.val):=by
      apply addLeftCancelCF (n:=b.val)
      rw [←Nat.add_assoc,addSub (Nat.le_of_lt b.isLt),Nat.add_left_comm b.val n,addSub h]
    have lt:a.val-b.val<n:=Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    change Int.ofNat (((n-b.val)+a.val)%n)=Int.ofNat a.val-Int.ofNat b.val
    rw [intSubNatOfLeCF _ _ h,E,modOnceCF S n _ lt]
  | isFalse h =>
    have hba:¬b≤a:=h
    rw [if_neg hba]
    have lt:(n-b.val)+a.val<n:= (Nat.add_lt_add_left (Nat.lt_of_not_ge h) (n-b.val)).trans_le (Nat.le_of_eq ((Nat.add_comm _ _).trans (addSub (Nat.le_of_lt b.isLt))))
    change Int.ofNat (((n-b.val)+a.val)%n)=Int.ofNat a.val-Int.ofNat b.val+(n:Int)
    rw [smallModPACF S _ _ lt]
    exact liftedSubCF n a.val b.val (Nat.le_of_lt b.isLt)

def fint (n:Nat) (hn:n≠0) (a:Int) : Fin n :=
  if 0≤a then ⟨a.natAbs%n,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  else ⟨(n-a.natAbs%n)%n,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩

theorem finIntValCF (S:NatSplitCert) (n:Nat) (hn:n≠0) (a:Int) :
    (fint n hn a).val=(a%(n:Int)).toNat := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    have E:=congrArg Int.toNat (signedCastValCF S m.succ hn a)
    exact E

end Peanlib.FinSigned
#print axioms Peanlib.FinSigned.finAddModCF
#print axioms Peanlib.FinSigned.finSubModCF
#print axioms Peanlib.FinSigned.finAddIteCF
#print axioms Peanlib.FinSigned.finSubIteCF
#print axioms Peanlib.FinSigned.finIntValCF
