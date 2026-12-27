import CanonicalSupport
import Mathlib.Algebra.BigOperators.Group.List.Basic
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ScopeListSum
universe u
theorem ofFnInversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    List.ofFn l.get=l := by
  apply basicExtGetPA shift zero _ _ (ofFnLenCF l.length l.get)
  intro i hi hj
  exact ofFnGetPA unshift l.length l.get i hi hj
end Peanlib.ScopeListSum
namespace Peanlib.FinTupleCons
def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
end Peanlib.FinTupleCons
namespace Peanlib.ListAntiFold
universe u
abbrev C := Replay.exportedNegative
abbrev groupDivCF {G:Type u}[Group G]:DivInvMonoid G:=(inferInstance:Group G).toDivInvMonoid
section MulGroup
variable {G:Type u}[Group G]
local instance (priority:=10000) cleanInv : Inv G := (groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne : One G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul : Mul G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul

theorem invOneCF : (1:G)⁻¹=1 := (mul_one (1:G)⁻¹).symm.trans (Group.inv_mul_cancel 1)
theorem mulInvCF (a:G):a*a⁻¹=1 := (congrArg (·*a⁻¹) (inv_inv a)).symm.trans (Group.inv_mul_cancel (a⁻¹))
theorem mulInvRevCF (a b:G):(a*b)⁻¹=b⁻¹*a⁻¹ := by
  have e:(a*b)*(b⁻¹*a⁻¹)=1 := by
    calc
      _=a*(b*(b⁻¹*a⁻¹)) := mul_assoc _ _ _
      _=a*((b*b⁻¹)*a⁻¹) := congrArg (a*·) (mul_assoc _ _ _).symm
      _=a*a⁻¹ := congrArg (a*·) ((congrArg (·*a⁻¹) (mulInvCF b)).trans (one_mul _))
      _=1 := mulInvCF a
  exact left_inv_eq_right_inv (Group.inv_mul_cancel (a*b)) e

end MulGroup
abbrev groupSubCF {G:Type u}[AddGroup G]:SubNegMonoid G:=(inferInstance:AddGroup G).toSubNegMonoid
section AddGroup
variable {G:Type u}[AddGroup G]
local instance (priority:=10000) cleanNeg : Neg G := (groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero : Zero G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd : Add G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd

theorem negZeroCF : -(0:G)=0 := (add_zero (-(0:G))).symm.trans (AddGroup.neg_add_cancel 0)
theorem addNegCF (a:G):a+(-a)=0 := (congrArg (·+(-a)) (neg_neg a)).symm.trans (AddGroup.neg_add_cancel (-a))
theorem negAddRevCF (a b:G):-(a+b)=(-b)+(-a) := by
  have e:(a+b)+((-b)+(-a))=0 := by
    calc
      _=a+(b+((-b)+(-a))) := add_assoc _ _ _
      _=a+((b+(-b))+(-a)) := congrArg (a+·) (add_assoc _ _ _).symm
      _=a+(-a) := congrArg (a+·) ((congrArg (·+(-a)) (addNegCF b)).trans (zero_add _))
      _=0 := addNegCF a
  exact left_neg_eq_right_neg (AddGroup.neg_add_cancel (a+b)) e

end AddGroup
end Peanlib.ListAntiFold
