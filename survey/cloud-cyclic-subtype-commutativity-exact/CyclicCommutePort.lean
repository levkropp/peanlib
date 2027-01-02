import GroupPowerAdditiveDual
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
namespace Peanlib.CloudCyclicCommute
open Peanlib.CloudGroupPowerSignedAdd Peanlib.CloudGroupPowerAdditiveDual
universe u
section Mul
variable {G:Type u} [g:Group G]
local instance (priority:=4000) cleanDiv : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) cleanMonoid : Monoid G := g.toDivInvMonoid.toMonoid
local instance (priority:=4000) cleanMul : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance (priority:=4000) cleanZPow : Pow G Int := @ZPow.toPow G g.toDivInvMonoid.toZPow
abbrev PowRange (x:G) := {a:G//∃ k:Int,x^k=a}
private def rangeMul (x:G) : Mul (PowRange x) where
  mul a b := ⟨a.val*b.val, by
    obtain ⟨m,hm⟩:=a.property
    obtain ⟨n,hn⟩:=b.property
    exact ⟨m+n,(signedAddPower x m n).trans (congrArg₂ (·*·) hm hn)⟩⟩
theorem mulCommutative (x:G) : @IsMulCommutative (PowRange x) (rangeMul x) := by
  refine @IsMulCommutative.mk _ (rangeMul x) ⟨?_⟩
  intro a b
  apply Subtype.ext
  change a.val*b.val=b.val*a.val
  obtain ⟨m,hm⟩:=a.property
  obtain ⟨n,hn⟩:=b.property
  exact (congrArg₂ (·*·) hm hn).symm.trans ((signedMulComm x m n).trans (congrArg₂ (·*·) hn hm))
end Mul
section Add
variable {G:Type u} [g:AddGroup G]
local instance (priority:=4000) cleanAdd : Add G := g.toSubNegMonoid.toAddMonoid.toAddSemigroup.toAdd
local instance (priority:=4000) cleanZSMul : ZSMul G := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) cleanSMul : SMul Int G := ZSMul.toSMul
abbrev ScalarRange (x:G) := {a:G//∃ k:Int,k•x=a}
private def rangeAdd (x:G) : Add (ScalarRange x) where
  add a b := ⟨a.val+b.val, by
    obtain ⟨m,hm⟩:=a.property
    obtain ⟨n,hn⟩:=b.property
    exact ⟨Int.add m n,(addZScalar x m n).trans (congrArg₂ (·+·) hm hn)⟩⟩
theorem addCommutative (x:G) : @IsAddCommutative (ScalarRange x) (rangeAdd x) := by
  refine @IsAddCommutative.mk _ (rangeAdd x) ⟨?_⟩
  intro a b
  apply Subtype.ext
  change a.val+b.val=b.val+a.val
  obtain ⟨m,hm⟩:=a.property
  obtain ⟨n,hn⟩:=b.property
  exact (congrArg₂ (·+·) hm hn).symm.trans ((zScalarAddComm x m n).trans (congrArg₂ (·+·) hn hm))
end Add
#print axioms PowRange
#print axioms rangeMul
#print axioms ScalarRange
#print axioms rangeAdd
#print axioms mulCommutative
#print axioms addCommutative
end Peanlib.CloudCyclicCommute
