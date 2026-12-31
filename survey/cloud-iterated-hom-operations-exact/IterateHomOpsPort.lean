import GroupPowerPort
import Mathlib.Algebra.Group.Hom.Defs
namespace Peanlib.CloudIterateHomOps
open Peanlib.CloudNatCastMapPrime
universe u v
private theorem step {X:Type u} (f:X→X) (n:Nat) (x:X) :
    f^[n.succ] x=f (f^[n] x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)

theorem iterMul {M:Type u} {F:Type v} [Mul M] [FunLike F M M] [MulHomClass F M M]
    (f:F) (n:Nat) (x y:M) : (⇑f)^[n] (x*y)=((⇑f)^[n] x)*((⇑f)^[n] y) := by
  refine propagate (fun k=>(⇑f)^[k] (x*y)=((⇑f)^[k] x)*((⇑f)^[k] y)) rfl ?_ n
  intro k ih;rw [step,step,step,ih,map_mul]
theorem iterAdd {M:Type u} {F:Type v} [Add M] [FunLike F M M] [AddHomClass F M M]
    (f:F) (n:Nat) (x y:M) : (⇑f)^[n] (x+y)=((⇑f)^[n] x)+((⇑f)^[n] y) := by
  refine propagate (fun k=>(⇑f)^[k] (x+y)=((⇑f)^[k] x)+((⇑f)^[k] y)) rfl ?_ n
  intro k ih;rw [step,step,step,ih,map_add]
theorem iterOne {M:Type u} {F:Type v} [One M] [FunLike F M M] [OneHomClass F M M]
    (f:F) (n:Nat) : (⇑f)^[n] 1=1 := by
  refine propagate (fun k=>(⇑f)^[k] 1=1) rfl ?_ n
  intro k ih;rw [step,ih,map_one]
theorem iterZero {M:Type u} {F:Type v} [Zero M] [FunLike F M M] [ZeroHomClass F M M]
    (f:F) (n:Nat) : (⇑f)^[n] 0=0 := by
  refine propagate (fun k=>(⇑f)^[k] 0=0) rfl ?_ n
  intro k ih;rw [step,ih,map_zero]

section Group
variable {M:Type u} {F:Type v} [g:Group M] [FunLike F M M] [MonoidHomClass F M M]
local instance (priority:=4000) cleanD : DivInvMonoid M := g.toDivInvMonoid
local instance (priority:=4000) cleanM : Monoid M := cleanD.toMonoid
local instance (priority:=4000) cleanMul : Mul M := cleanM.toMulOneClass.toMul
local instance (priority:=4000) cleanOne : One M := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanInv : Inv M := cleanD.toInv
local instance (priority:=4000) cleanDiv : Div M := cleanD.toDiv
private theorem mapInvCF (f:F) (x:M) : f x⁻¹=(f x)⁻¹ := by
  have e:=congrArg (fun z:M=>f z) (g.inv_mul_cancel x)
  rw [map_mul,map_one] at e
  have q:=congrArg (fun z:M=>z*(f x)⁻¹) e
  rw [mul_assoc,mul_inv_cancel,mul_one,one_mul] at q
  exact q
theorem iterInv (f:F) (n:Nat) (x:M) : (⇑f)^[n] x⁻¹=((⇑f)^[n] x)⁻¹ := by
  refine propagate (fun k=>(⇑f)^[k] x⁻¹=((⇑f)^[k] x)⁻¹) rfl ?_ n
  intro k ih;rw [step,step,ih,mapInvCF]
theorem iterDiv (f:F) (n:Nat) (x y:M) : (⇑f)^[n] (x/y)=((⇑f)^[n] x)/((⇑f)^[n] y) := by
  rw [cleanD.div_eq_mul_inv,cleanD.div_eq_mul_inv,iterMul,iterInv]
end Group

section AddGroup
variable {M:Type u} {F:Type v} [g:AddGroup M] [FunLike F M M] [AddMonoidHomClass F M M]
local instance (priority:=4000) cleanSN : SubNegMonoid M := g.toSubNegMonoid
local instance (priority:=4000) cleanAM : AddMonoid M := cleanSN.toAddMonoid
local instance (priority:=4000) cleanAdd : Add M := cleanAM.toAddZeroClass.toAdd
local instance (priority:=4000) cleanZero : Zero M := cleanAM.toAddZeroClass.toZero
local instance (priority:=4000) cleanNeg : Neg M := cleanSN.toNeg
local instance (priority:=4000) cleanSub : Sub M := cleanSN.toSub
private theorem mapNegCF (f:F) (x:M) : f (-x)= -(f x) := by
  have e:=congrArg (fun z:M=>f z) (g.neg_add_cancel x)
  rw [map_add,map_zero] at e
  have q:=congrArg (fun z:M=>z+ -(f x)) e
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at q
  exact q
theorem iterNeg (f:F) (n:Nat) (x:M) : (⇑f)^[n] (-x)= -((⇑f)^[n] x) := by
  refine propagate (fun k=>(⇑f)^[k] (-x)= -((⇑f)^[k] x)) rfl ?_ n
  intro k ih;rw [step,step,ih,mapNegCF]
theorem iterSub (f:F) (n:Nat) (x y:M) : (⇑f)^[n] (x-y)=((⇑f)^[n] x)-((⇑f)^[n] y) := by
  rw [cleanSN.sub_eq_add_neg,cleanSN.sub_eq_add_neg,iterAdd,iterNeg]
end AddGroup
end Peanlib.CloudIterateHomOps
