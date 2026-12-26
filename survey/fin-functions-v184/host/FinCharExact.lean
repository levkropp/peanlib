import PrimeCharPA
import Mathlib.Algebra.CharP.Basic
namespace Peanlib.FinCharExact
open Peanlib.Compare Peanlib.PrimeCharPA
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev CleanNZ (n:Nat):Prop:=@NeZero Nat ⟨0⟩ n

def castCF {n:Nat}[CleanNZ n](a:Nat):Fin n:=Fin.ofNat n a

theorem modSmallCF {n a:Nat}(h:a<n) : a%n=a := by
  have hn:0<n:=Nat.lt_of_le_of_lt (Nat.zero_le a) h
  have e:n*(a/n)+a%n=n*0+a:=(Peanlib.Compare.splitNat hn a).trans ((Nat.zero_add a).symm.trans (congrArg (·+a) (Nat.mul_zero n).symm))
  exact (splitUnique (Nat.mod_lt a hn) h e).2

theorem modAddLeft {n:Nat}(hn:0<n)(a b:Nat) : (a%n+b)%n=(a+b)%n := by
  apply readBalanced (u:=a/n) (v:=0)
  calc
    _=n*(a/n)+(a%n+b):=Nat.add_comm _ _
    _=(n*(a/n)+a%n)+b:=(Nat.add_assoc _ _ _).symm
    _=a+b:=congrArg (·+b) (Peanlib.Compare.splitNat hn a)
    _=_:=rfl

theorem modAddRight {n:Nat}(hn:0<n)(a b:Nat) : (a+b%n)%n=(a+b)%n :=
  (congrArg (·%n) (Nat.add_comm _ _)).trans ((modAddLeft hn b a).trans (congrArg (·%n) (Nat.add_comm b a)))

theorem addAssocCF {n:Nat}[h:CleanNZ n](a b c:Fin n) : Fin.add (Fin.add a b) c=Fin.add a (Fin.add b c) := by
  apply Fin.eq_of_val_eq
  change ((a.val+b.val)%n+c.val)%n=(a.val+(b.val+c.val)%n)%n
  have hn:0<n:=Nat.pos_of_ne_zero h.out
  exact (modAddLeft hn _ _).trans ((congrArg (·%n) (Nat.add_assoc _ _ _)).trans (modAddRight hn _ _).symm)

theorem zeroAddCF {n:Nat}[h:CleanNZ n](a:Fin n) : Fin.add (castCF 0) a=a := by
  apply Fin.eq_of_val_eq
  change (0%n+a.val)%n=a.val
  have hn:0<n:=Nat.pos_of_ne_zero h.out
  exact (modAddLeft hn 0 a.val).trans ((congrArg (·%n) (Nat.zero_add _)).trans (modSmallCF a.isLt))
theorem addZeroCF {n:Nat}[h:CleanNZ n](a:Fin n) : Fin.add a (castCF 0)=a := by
  apply Fin.eq_of_val_eq
  change (a.val+0%n)%n=a.val
  exact (modAddRight (Nat.pos_of_ne_zero h.out) a.val 0).trans (modSmallCF a.isLt)
theorem castSuccCF {n:Nat}[h:CleanNZ n](a:Nat) : (castCF (a+1):Fin n)=Fin.add (castCF a) (castCF 1) := by
  apply Fin.eq_of_val_eq
  change (a+1)%n=(a%n+1%n)%n
  have hn:0<n:=Nat.pos_of_ne_zero h.out
  exact ((modAddLeft hn a (1%n)).trans (modAddRight hn a 1)).symm

@[instance_reducible] def finAMO (n:Nat)[CleanNZ n] : AddMonoidWithOne (Fin n) where
  add := Fin.add
  add_assoc := addAssocCF
  zero := castCF 0
  zero_add := zeroAddCF
  add_zero := addZeroCF
  nsmul := @nsmulRec (Fin n) ⟨castCF 0⟩ ⟨Fin.add⟩
  nsmul_zero := fun _=>rfl
  nsmul_succ := fun _ _=>rfl
  one := castCF 1
  natCast := castCF
  natCast_zero := rfl
  natCast_succ := castSuccCF

theorem exact_charP (n:Nat)[CleanNZ n] : @CharP (Fin n) (finAMO n) n := by
  refine @CharP.mk (Fin n) (finAMO n) n ?_
  intro a
  change castCF a=castCF 0↔n∣a
  exact (⟨congrArg Fin.val,fun h=>@Fin.eq_of_val_eq n (castCF a) (castCF 0) h⟩ : castCF a=(castCF 0:Fin n) ↔ a%n=0%n).trans (zeroPA n a)
end Peanlib.FinCharExact
#print axioms Peanlib.FinCharExact.finAMO
#print axioms Peanlib.FinCharExact.exact_charP


