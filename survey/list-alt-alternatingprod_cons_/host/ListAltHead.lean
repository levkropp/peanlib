-- DRAFT: specialize the already fully PA-backed finite append recurrence to the first index,
-- while preserving the complete original arbitrary tail and carrier.
import ListAltAppend
open Peanlib.ListAntiFold Peanlib.ListAlternatingFold
namespace Peanlib.ListAltHead
universe u
set_option maxHeartbeats 0
section Mul
variable {G:Type u}[CommGroup G]
local instance (priority:=10000) cleanOne : One G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanInv : Inv G := (groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanMul : Mul G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul
local instance (priority:=10000) cleanDiv : Div G := (groupDivCF (G:=G)).toDiv
local instance (priority:=10000) cleanZPow : ZPow G := (groupDivCF (G:=G)).toZPow
theorem exact_alternatingProd_cons' (a:G)(l:List G):List.alternatingProd (a::l)=a*(List.alternatingProd l)⁻¹ := by
  have h:=exact_alternatingProd_append [a] l
  change List.alternatingProd (a::l)=a*(List.alternatingProd l)^signPowCF 1 at h
  rw [signNegCF 1 (fun e=>Nat.noConfusion e),zpowNegOneCF] at h
  exact h
theorem exact_alternatingProd_cons (a:G)(l:List G):List.alternatingProd (a::l)=a/List.alternatingProd l :=
  (exact_alternatingProd_cons' a l).trans ((groupDivCF (G:=G)).div_eq_mul_inv a _).symm
end Mul
section Add
variable {G:Type u}[AddCommGroup G]
local instance (priority:=10000) cleanZero : Zero G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanNeg : Neg G := (groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanAdd : Add G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd
local instance (priority:=10000) cleanSub : Sub G := (groupSubCF (G:=G)).toSub
local instance (priority:=10000) cleanZSMul : ZSMul G := (groupSubCF (G:=G)).toZSMul
theorem exact_alternatingSum_cons' (a:G)(l:List G):List.alternatingSum (a::l)=a+(-List.alternatingSum l) := by
  have h:=exact_alternatingSum_append [a] l
  change List.alternatingSum (a::l)=a+signPowCF 1•List.alternatingSum l at h
  rw [signNegCF 1 (fun e=>Nat.noConfusion e),zsmulNegOneCF] at h
  exact h
theorem exact_alternatingSum_cons (a:G)(l:List G):List.alternatingSum (a::l)=a-List.alternatingSum l :=
  (exact_alternatingSum_cons' a l).trans ((groupSubCF (G:=G)).sub_eq_add_neg a _).symm
end Add
end Peanlib.ListAltHead
