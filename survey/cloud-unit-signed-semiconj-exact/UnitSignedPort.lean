import GroupPowerPort
import ConjReach
import Mathlib.Algebra.Group.Commute.Units
namespace Peanlib.CloudUnitSigned
open Peanlib.CloudGroupPower Peanlib.CloudConjReach
universe u
set_option linter.unusedSectionVars false
section Mul
variable {M:Type u} [Monoid M]
private def unitNat (n:Nat) (u:Mˣ) : Mˣ :=
  ⟨u.val^n,u.inv^n,productOnePower n u.val_inv,productOnePower n u.inv_val⟩
private def unitSigned (n:Int) (u:Mˣ) : Mˣ :=
  match n with
  | .ofNat k=>unitNat k u
  | .negSucc k=>(unitNat (k+1) u)⁻¹
theorem semiUnit {a:M} {x y:Mˣ} (h:SemiconjBy a x.val y.val) : ∀ n:Int,SemiconjBy a (unitSigned n x).val (unitSigned n y).val := by
  intro n
  cases n with
  | ofNat k=>exact semiPow h k
  | negSucc k=>exact semiPow (SemiconjBy.units_inv_right h) (k+1)
theorem unitRight {a:M} {u:Mˣ} (h:Commute a u.val) (n:Int) : Commute a (unitSigned n u).val := semiUnit h n
theorem unitLeft {a:M} {u:Mˣ} (h:Commute u.val a) (n:Int) : Commute (unitSigned n u).val a := (unitRight h.symm n).symm
variable {a:M}
theorem unitPower (n:Nat) : IsUnit a→IsUnit (a^n) := by
  intro ⟨u,e⟩
  exact ⟨unitNat n u,congrArg (fun z:M=>z^n) e⟩
end Mul
section Add
variable {M:Type u} [AddMonoid M]
private def unitScalar (n:Nat) (u:AddUnits M) : AddUnits M :=
  ⟨n•u.val,n•u.neg,sumScalarEqZero n u.val_neg,sumScalarEqZero n u.neg_val⟩
private def unitSignedScalar (n:Int) (u:AddUnits M) : AddUnits M :=
  match n with
  | .ofNat k=>unitScalar k u
  | .negSucc k=> -(unitScalar (k+1) u)
theorem semiAddUnit {a:M} {x y:AddUnits M} (h:AddSemiconjBy a x.val y.val) : ∀ n:Int,AddSemiconjBy a (unitSignedScalar n x).val (unitSignedScalar n y).val := by
  intro n
  cases n with
  | ofNat k=>exact semiSMul h k
  | negSucc k=>exact semiSMul (AddSemiconjBy.addUnits_neg_right h) (k+1)
theorem addUnitRight {a:M} {u:AddUnits M} (h:AddCommute a u.val) (n:Int) : AddCommute a (unitSignedScalar n u).val := semiAddUnit h n
theorem addUnitLeft {a:M} {u:AddUnits M} (h:AddCommute u.val a) (n:Int) : AddCommute (unitSignedScalar n u).val a := (addUnitRight h.symm n).symm
variable {a:M}
theorem unitScalarPower (n:Nat) : IsAddUnit a→IsAddUnit (n•a) := by
  intro ⟨u,e⟩
  exact ⟨unitScalar n u,congrArg (fun z:M=>n•z) e⟩
end Add
end Peanlib.CloudUnitSigned
