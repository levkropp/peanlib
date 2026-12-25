import NatModList
namespace Peanlib.NatMultisetScalar
open Peanlib.NatModList
theorem sumPerm {a b:List Nat} (h:a.Perm b) : sumNat a=sumNat b := by
  induction h with
  | nil => rfl
  | cons x h ih => exact congrArg (Nat.add x) ih
  | swap x y l =>
    change y+(x+sumNat l)=x+(y+sumNat l)
    exact (Nat.add_assoc _ _ _).symm.trans ((congrArg (fun z=>z+sumNat l) (Nat.add_comm y x)).trans (Nat.add_assoc _ _ _))
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
theorem prodPerm {a b:List Nat} (h:a.Perm b) : prodNat a=prodNat b := by
  induction h with
  | nil => rfl
  | cons x h ih => exact congrArg (Nat.mul x) ih
  | swap x y l =>
    change y*(x*prodNat l)=x*(y*prodNat l)
    exact (mulAssoc _ _ _).symm.trans ((congrArg (fun z=>z*prodNat l) (Nat.mul_comm y x)).trans (mulAssoc _ _ _))
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
def sumCF (s:Multiset Nat) : Nat :=
  Quot.liftOn s sumNat (fun _ _ h=>sumPerm h)
def prodCF (s:Multiset Nat) : Nat :=
  Quot.liftOn s prodNat (fun _ _ h=>prodPerm h)
end Peanlib.NatMultisetScalar
#print axioms Peanlib.NatMultisetScalar.sumPerm
#print axioms Peanlib.NatMultisetScalar.prodPerm
#print axioms Peanlib.NatMultisetScalar.sumCF
#print axioms Peanlib.NatMultisetScalar.prodCF
theorem rawSumCFTest (s:Multiset Nat) : s.sum=Peanlib.NatMultisetScalar.sumCF s := rfl
theorem rawProdCFTest (s:Multiset Nat) : s.prod=Peanlib.NatMultisetScalar.prodCF s := rfl
