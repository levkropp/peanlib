import GroupPowerBasicDraft
import Mathlib.Algebra.Order.Archimedean.Basic
set_option linter.unusedSectionVars false
namespace Peanlib.CloudDualArch
open Peanlib.CloudGroupPowerBasic Peanlib.CloudNatCastMapPrime
universe u
section
variable {G:Type u} [g:CommGroup G] [o:PartialOrder G] [ord:IsOrderedMonoid G] [MulArchimedean G]
local instance cleanCG : CommMonoid G := g.toCommMonoid
local instance cleanG : Group G := g.toGroup
local instance cleanD : DivInvMonoid G := g.toGroup.toDivInvMonoid
local instance cleanM : Monoid G := cleanD.toMonoid
local instance cleanMO : MulOneClass G := cleanM.toMulOneClass
local instance cleanMul : Mul G := cleanMO.toMul
local instance cleanOne : One G := cleanMO.toMulOne.toOne
local instance cleanOfNatOne : OfNat G 1 := ⟨cleanOne.one⟩
local instance cleanInv : Inv G := cleanD.toInv
local instance cleanPow : Pow G Nat := @NPow.toPow G cleanM.toNPow
local instance cleanPre : Preorder G := o.toPreorder
local instance cleanLE : LE G := cleanPre.toLE
local instance cleanLT : LT G := cleanPre.toLT
private theorem invOneCF : (1:G)⁻¹=1 := by
  have h:=inv_mul_cancel (1:G)
  rw [mul_one] at h
  exact h
private theorem inverseLE {x y:G} (h:x≤y) : y⁻¹≤x⁻¹ := by
  have h1:=ord.mul_le_mul_right x y h y⁻¹
  have t:=ord.mul_le_mul_left _ _ h1 x⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel,one_mul] at t
  exact t
private theorem inverseLT {x y:G} (h:x<y) : y⁻¹<x⁻¹ := by
  apply lt_of_le_of_ne (inverseLE h.le)
  intro he
  have e:=congrArg (fun z:G=>z⁻¹) he
  rw [inv_inv,inv_inv] at e
  exact (ne_of_lt h) e.symm
local instance tagCM : CommMonoid (OrderDual G) := cleanCG
local instance tagPO : PartialOrder (OrderDual G) where
  le := fun x y=> (show G from y)≤(show G from x)
  lt := fun x y=> (show G from y)<(show G from x)
  le_refl := fun x=>o.le_refl x
  le_trans := fun x y z h k=>o.le_trans z y x k h
  lt_iff_le_not_ge := fun x y=>o.toPreorder.lt_iff_le_not_ge y x
  le_antisymm := fun x y h k=>o.le_antisymm x y k h
theorem dualMul : MulArchimedean (OrderDual G) := ⟨by
  intro x y hy
  change (show G from y)<(1:G) at hy
  have hp:=inverseLT hy
  rw [invOneCF] at hp
  obtain ⟨n,hn⟩:=MulArchimedean.arch ((show G from x)⁻¹) hp
  have hl:=inverseLE hn
  rw [invNatPower,inv_inv,inv_inv] at hl
  exact ⟨n,hl⟩⟩
end
section
variable {G:Type u} [g:AddCommGroup G] [o:PartialOrder G] [ord:IsOrderedAddMonoid G] [Archimedean G]
local instance cleanACG : AddCommMonoid G := g.toAddCommMonoid
local instance cleanAG : AddGroup G := g.toAddGroup
local instance cleanSN : SubNegMonoid G := cleanAG.toSubNegMonoid
local instance cleanAM : AddMonoid G := g.toAddCommMonoid.toAddMonoid
local instance cleanAdd : Add G := cleanAM.toAddSemigroup.toAdd
local instance cleanZero : Zero G := cleanAM.toAddZeroClass.toZero
local instance cleanNeg : Neg G := cleanSN.toNeg
local instance cleanNSmul : SMul Nat G := @NSMul.toSMul G cleanAM.toNSMul
local instance cleanPreA : Preorder G := o.toPreorder
local instance cleanLEA : LE G := cleanPreA.toLE
local instance cleanLTA : LT G := cleanPreA.toLT
private theorem negZeroCF : -(0:G)=0 := by
  have h:=neg_add_cancel (0:G)
  rw [add_zero] at h
  exact h
private theorem negLE {x y:G} (h:x≤y) : -y≤-x := by
  have h1:=ord.add_le_add_right x y h (-y)
  have t:=ord.add_le_add_left _ _ h1 (-x)
  rw [add_assoc,add_neg_cancel,add_zero,neg_add_cancel,zero_add] at t
  exact t
private theorem negLT {x y:G} (h:x<y) : -y< -x := by
  apply lt_of_le_of_ne (negLE h.le)
  intro he
  have e:=congrArg (fun z:G=>-z) he
  rw [neg_neg,neg_neg] at e
  exact (ne_of_lt h) e.symm
local instance tagACM : AddCommMonoid (OrderDual G) := cleanACG
local instance tagPOA : PartialOrder (OrderDual G) where
  le := fun x y=> (show G from y)≤(show G from x)
  lt := fun x y=> (show G from y)<(show G from x)
  le_refl := fun x=>o.le_refl x
  le_trans := fun x y z h k=>o.le_trans z y x k h
  lt_iff_le_not_ge := fun x y=>o.toPreorder.lt_iff_le_not_ge y x
  le_antisymm := fun x y h k=>o.le_antisymm x y k h
private theorem negScalarCF (a:G) (n:Nat):n•(-a)= -(n•a) := by
  refine propagate (fun n=>n•(-a)= -(n•a)) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,negZeroCF]
  · intro k ih
    rw [succ_nsmul (-a) k,succ_nsmul a k,ih]
    let x:=k•a
    have e:(-x+ -a)+(x+a)=0:=by
      rw [add_assoc,←add_assoc (-a) x a,add_comm (-a) x,add_assoc x (-a) a,neg_add_cancel,add_zero,neg_add_cancel]
    have h:=congrArg (fun t:G=>t+ -(x+a)) e
    rw [add_assoc,add_neg_cancel,add_zero,zero_add] at h
    exact h
theorem dualAdd : Archimedean (OrderDual G) := ⟨by
  intro x y hy
  change (show G from y)<(0:G) at hy
  have hp:=negLT hy
  rw [negZeroCF] at hp
  obtain ⟨n,hn⟩:=Archimedean.arch (-(show G from x)) hp
  have hl:=negLE hn
  rw [negScalarCF,neg_neg,neg_neg] at hl
  exact ⟨n,hl⟩⟩
end
end Peanlib.CloudDualArch
