import WordPort
import Mathlib.Algebra.Order.Interval.Basic
namespace Peanlib.CloudIntervalPower
open Peanlib.CloudNatCastMapPrime
set_option linter.translateGenerateName false
universe u
section
variable {A:Type u} [m:Monoid A] [o:Preorder A] [MulLeftMono A] [MulRightMono A]
local instance (priority:=4000) cleanLE : LE A := o.toLE
local instance (priority:=4000) cleanLT : LT A := o.toLT
private theorem powLE {a b:A} (h:a≤b) (n:Nat):a^n≤b^n := by
  refine propagate (fun n=>a^n≤b^n) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ,pow_succ]
    exact mul_le_mul' ih h
local instance (priority:=4000) cleanPow : Pow (NonemptyInterval A) Nat := ⟨fun s n=>⟨s.toProd^n,powLE s.fst_le_snd n⟩⟩
theorem pairPow (s:NonemptyInterval A) (n:Nat) : (s^n).toProd=s.toProd^n:=rfl
theorem fstPow (s:NonemptyInterval A) (n:Nat) : (s^n).fst=s.fst^n:=rfl
theorem sndPow (s:NonemptyInterval A) (n:Nat) : (s^n).snd=s.snd^n:=rfl
theorem purePow (a:A) (n:Nat) : (NonemptyInterval.pure a)^n=NonemptyInterval.pure (a^n):=rfl
end
section
variable {A:Type u} [m:AddMonoid A] [o:Preorder A] [AddLeftMono A] [AddRightMono A]
local instance (priority:=4000) cleanLEA : LE A := o.toLE
local instance (priority:=4000) cleanLTA : LT A := o.toLT
local instance (priority:=4000) cleanProdAM : AddMonoid (A×A) where
  add := fun p q => (p.1+q.1,p.2+q.2)
  add_assoc := by intro p q r; exact Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := (0,0)
  zero_add := by intro p; exact Prod.ext (zero_add _) (zero_add _)
  add_zero := by intro p; exact Prod.ext (add_zero _) (add_zero _)
  nsmul := fun n p => (n•p.1,n•p.2)
  nsmul_zero := by intro p; exact Prod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ := by intro n p; exact Prod.ext (succ_nsmul _ _) (succ_nsmul _ _)
private theorem nsmulLE {a b:A} (h:a≤b) (n:Nat):n•a≤n•b := by
  refine propagate (fun n=>n•a≤n•b) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul]
  · intro k ih
    rw [succ_nsmul,succ_nsmul]
    exact add_le_add ih h
local instance (priority:=4000) cleanNSmul : SMul Nat (NonemptyInterval A) := ⟨fun n s=>⟨n•s.toProd,nsmulLE s.fst_le_snd n⟩⟩
theorem pairNsmul (s:NonemptyInterval A) (n:Nat) : (n•s).toProd=n•s.toProd:=rfl
theorem fstNsmul (s:NonemptyInterval A) (n:Nat) : (n•s).fst=n•s.fst:=rfl
theorem sndNsmul (s:NonemptyInterval A) (n:Nat) : (n•s).snd=n•s.snd:=rfl
theorem pureNsmul (a:A) (n:Nat) : n•(NonemptyInterval.pure a)=NonemptyInterval.pure (n•a):=rfl
end
end Peanlib.CloudIntervalPower
