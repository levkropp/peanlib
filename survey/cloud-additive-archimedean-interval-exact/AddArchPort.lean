import ArchIcoPort
set_option linter.unusedVariables false
namespace Peanlib.CloudAddArch
open Peanlib.CloudSignedArch
universe u
variable {A:Type u} [a:AddCommGroup A] [o:LinearOrder A] [ord:IsOrderedAddMonoid A] [Archimedean A]
local instance cleanAM : AddMonoid A := a.toAddCommMonoid.toAddMonoid
local instance cleanAMC : AddCommMonoid A := a.toAddCommMonoid
local instance cleanAG : AddGroup A := a.toAddGroup
local instance cleanSubNeg : SubNegMonoid A := a.toAddGroup.toSubNegMonoid
local instance (priority:=4000) cleanAdd : Add A := cleanAM.toAddSemigroup.toAdd
local instance (priority:=4000) cleanZero : Zero A := cleanAM.toAddZeroClass.toZero
local instance (priority:=4000) cleanNeg : Neg A := cleanSubNeg.toNeg
local instance (priority:=4000) cleanSub : Sub A := cleanSubNeg.toSub
local instance (priority:=4000) cleanNSmul : SMul Nat A := @NSMul.toSMul A cleanAM.toNSMul
local instance (priority:=4000) cleanZSmul : SMul Int A := @ZSMul.toSMul A cleanSubNeg.toZSMul
private def tag (x:A):Multiplicative A := x
private def untag (x:Multiplicative A):A := x
local instance cleanP : PartialOrder A := o.toPartialOrder
local instance cleanPre : Preorder A := o.toPartialOrder.toPreorder
local instance cleanLE : LE A := cleanPre.toLE
local instance cleanLT : LT A := cleanPre.toLT
local instance tagGroup : CommGroup (Multiplicative A) where
  mul := fun x y=>tag ((untag x)+(untag y))
  mul_assoc := fun x y z=>congrArg tag (add_assoc (untag x) (untag y) (untag z))
  one := tag (0:A)
  one_mul := fun x=>congrArg tag (zero_add (untag x))
  mul_one := fun x=>congrArg tag (add_zero (untag x))
  npow := fun n x=>tag (n•(untag x))
  npow_zero := fun x=>congrArg tag (zero_nsmul (untag x))
  npow_succ := fun n x=>congrArg tag (succ_nsmul (untag x) n)
  inv := fun x=>tag (-(untag x))
  div := fun x y=>tag ((untag x)-(untag y))
  zpow := fun n x=>tag (n•(untag x))
  div_eq_mul_inv := fun x y=>congrArg tag (sub_eq_add_neg (untag x) (untag y))
  zpow_zero' := fun x=>congrArg tag (zero_zsmul (untag x))
  zpow_succ' := fun n x=>congrArg tag (SubNegMonoid.zsmul_succ' n (untag x))
  zpow_neg' := fun n x=>congrArg tag (SubNegMonoid.zsmul_neg' n (untag x))
  inv_mul_cancel := fun x=>congrArg tag (neg_add_cancel (untag x))
  mul_comm := fun x y=>congrArg tag (add_comm (untag x) (untag y))
local instance tagOrder : LinearOrder (Multiplicative A) := o
local instance tagCM : CommMonoid (Multiplicative A) := tagGroup.toCommMonoid
local instance tagPO : PartialOrder (Multiplicative A) := tagOrder.toPartialOrder
local instance tagPre : Preorder (Multiplicative A) := tagOrder.toPartialOrder.toPreorder
local instance tagOrd : IsOrderedMonoid (Multiplicative A) where
  mul_le_mul_left x y h z := ord.add_le_add_left (untag x) (untag y) h (untag z)
  mul_le_mul_right x y h z := ord.add_le_add_right (untag x) (untag y) h (untag z)
local instance tagArch : MulArchimedean (Multiplicative A) where
  arch x y h := Archimedean.arch (untag x) h
theorem nearAdd {b:A} (hb:0<b) (x:A) : ∃! k:Int,k•b≤x ∧ x<(Int.add k (Int.ofNat 1))•b :=
  Peanlib.CloudSignedArch.nearMul (G:=Multiplicative A) (a:=tag b) hb (tag x)
theorem nearSub {b:A} (hb:0<b) (x:A) : ∃! k:Int,0≤x-k•b ∧ x-k•b<b :=
  Peanlib.CloudArchIco.nearDiv (G:=Multiplicative A) (a:=tag b) hb (tag x)
theorem subIco {b:A} (hb:0<b) (x y:A) : ∃! k:Int,x-k•b∈Set.Ico y (y+b) :=
  Peanlib.CloudArchIco.divIco (G:=Multiplicative A) (a:=tag b) hb (tag x) (tag y)
theorem addIco {b:A} (hb:0<b) (x y:A) : ∃! k:Int,x+k•b∈Set.Ico y (y+b) :=
  Peanlib.CloudArchIco.mulIco (G:=Multiplicative A) (a:=tag b) hb (tag x) (tag y)
theorem addIoc {b:A} (hb:0<b) (x y:A) : ∃! k:Int,x+k•b∈Set.Ioc y (y+b) :=
  Peanlib.CloudArchIco.mulIoc (G:=Multiplicative A) (a:=tag b) hb (tag x) (tag y)
theorem subIoc {b:A} (hb:0<b) (x y:A) : ∃! k:Int,x-k•b∈Set.Ioc y (y+b) :=
  Peanlib.CloudArchIco.divIoc (G:=Multiplicative A) (a:=tag b) hb (tag x) (tag y)
end Peanlib.CloudAddArch
