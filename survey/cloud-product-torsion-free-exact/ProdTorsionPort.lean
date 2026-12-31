import WordPort
import Mathlib.Algebra.Group.Prod
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Peanlib.CloudProdTorsion
open Peanlib.CloudNatCastMapPrime
universe u v
variable {A:Type u} {B:Type v}
section Mul
variable [Monoid A] [Monoid B] [IsMulTorsionFree A] [IsMulTorsionFree B]
local instance (priority:=4000) cleanProdM : Monoid (A×B) where
  mul := fun a b=>(a.1*b.1,a.2*b.2)
  mul_assoc := fun a b c=>Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one := (1,1)
  one_mul := fun a=>Prod.ext (one_mul _) (one_mul _)
  mul_one := fun a=>Prod.ext (mul_one _) (mul_one _)
  npow := fun n a=>(a.1^n,a.2^n)
  npow_zero := fun a=>Prod.ext (pow_zero _) (pow_zero _)
  npow_succ := fun n a=>Prod.ext (pow_succ _ _) (pow_succ _ _)
private theorem pairPow (a:A×B) (n:Nat):(a^n).1=a.1^n ∧ (a^n).2=a.2^n := by
  refine propagate (fun n=>(a^n).1=a.1^n ∧ (a^n).2=a.2^n) ?_ ?_ n
  · exact ⟨rfl,rfl⟩
  · intro k ih
    constructor
    · rw [pow_succ (a:A×B),pow_succ (a.1:A)]
      exact congrArg (fun z:A=>z*a.1) ih.1
    · rw [pow_succ (a:A×B),pow_succ (a.2:B)]
      exact congrArg (fun z:B=>z*a.2) ih.2
theorem pairTorsionFree : IsMulTorsionFree (A×B) where
  pow_left_injective n hn a b hab := by
    have h1:=congrArg Prod.fst hab
    have h2:=congrArg Prod.snd hab
    rw [(pairPow a n).1,(pairPow b n).1] at h1
    rw [(pairPow a n).2,(pairPow b n).2] at h2
    exact Prod.ext (IsMulTorsionFree.pow_left_injective hn h1) (IsMulTorsionFree.pow_left_injective hn h2)
end Mul
section Add
variable [AddMonoid A] [AddMonoid B] [IsAddTorsionFree A] [IsAddTorsionFree B]
local instance (priority:=4000) cleanProdAM : AddMonoid (A×B) where
  add := fun a b=>(a.1+b.1,a.2+b.2)
  add_assoc := fun a b c=>Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := (0,0)
  zero_add := fun a=>Prod.ext (zero_add _) (zero_add _)
  add_zero := fun a=>Prod.ext (add_zero _) (add_zero _)
  nsmul := fun n a=>(n•a.1,n•a.2)
  nsmul_zero := fun a=>Prod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ := fun n a=>Prod.ext (succ_nsmul _ _) (succ_nsmul _ _)
private theorem pairNsmul (a:A×B) (n:Nat):(n•a).1=n•a.1 ∧ (n•a).2=n•a.2 := by
  refine propagate (fun n=>(n•a).1=n•a.1 ∧ (n•a).2=n•a.2) ?_ ?_ n
  · exact ⟨rfl,rfl⟩
  · intro k ih
    constructor
    · rw [succ_nsmul (a:A×B) k,succ_nsmul (a.1:A) k]
      exact congrArg (fun z:A=>z+a.1) ih.1
    · rw [succ_nsmul (a:A×B) k,succ_nsmul (a.2:B) k]
      exact congrArg (fun z:B=>z+a.2) ih.2
theorem pairAddTorsionFree : IsAddTorsionFree (A×B) where
  nsmul_right_injective n hn a b hab := by
    have h1:=congrArg Prod.fst hab
    have h2:=congrArg Prod.snd hab
    rw [(pairNsmul a n).1,(pairNsmul b n).1] at h1
    rw [(pairNsmul a n).2,(pairNsmul b n).2] at h2
    exact Prod.ext (IsAddTorsionFree.nsmul_right_injective hn h1) (IsAddTorsionFree.nsmul_right_injective hn h2)
end Add
end Peanlib.CloudProdTorsion
