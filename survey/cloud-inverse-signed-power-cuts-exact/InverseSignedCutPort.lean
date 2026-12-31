import GroupPowerBasicDraft
import Mathlib.Algebra.Group.Basic
namespace Peanlib.CloudInverseSignedCut
open Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPower
universe u
variable {G:Type u} [d:DivisionMonoid G]
local instance (priority:=4000) cleanDivInv : DivInvMonoid G := d.toDivInvMonoid
local instance (priority:=4000) cleanMonoid : Monoid G := cleanDivInv.toMonoid
local instance (priority:=4000) cleanOne : One G := cleanMonoid.toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul G := cleanMonoid.toMulOneClass.toMul
local instance (priority:=4000) cleanInv : Inv G := cleanDivInv.toInv
local instance (priority:=4000) cleanPowInt : Pow G Int := @ZPow.toPow G cleanDivInv.toZPow
theorem inverseSignedNeg (a:G) (n:Int) : a⁻¹^n=a^(Int.neg n) :=
  (inverseSignedPower a n).trans (negSignedPower a n).symm
theorem mulNegOne (a b:G) : (a*b)^(Int.negSucc 0)=b^(Int.negSucc 0)*a^(Int.negSucc 0) := by
  have h (x:G) : x^(Int.negSucc 0)=x⁻¹ := by
    have e:=negSignedPower x (Int.ofNat 1)
    change x^(Int.negSucc 0)=(x^((1:Nat):Int))⁻¹ at e
    rw [natCastZPower,pow_one] at e;exact e
  rw [h,h,h,d.mul_inv_rev]
end Peanlib.CloudInverseSignedCut
