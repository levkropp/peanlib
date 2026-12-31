import WordPort
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudNonnegArch
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {A:Type u} [g:AddCommMonoid A] [o:PartialOrder A] [ord:IsOrderedAddMonoid A] [Archimedean A]
local instance cleanAM : AddMonoid A := g.toAddMonoid
local instance cleanPre : Preorder A := o.toPreorder
local instance cleanLE : LE A := o.toPreorder.toLE
local instance cleanLT : LT A := o.toPreorder.toLT
local instance cleanAdd : Add A := cleanAM.toAddSemigroup.toAdd
local instance cleanZero : Zero A := cleanAM.toAddZeroClass.toZero
local instance cleanSMul : SMul Nat A := @NSMul.toSMul A cleanAM.toNSMul
private theorem sumNonneg {x y:A} (hx:0≤x) (hy:0≤y):0≤x+y := by
  have h:=ord.add_le_add_right 0 y hy x
  rw [add_zero] at h
  exact hx.trans h
private theorem scalarNonneg {x:A} (hx:0≤x) (n:Nat):0≤n•x := by
  refine propagate (fun n=>0≤n•x) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k ih;rw [succ_nsmul];exact sumNonneg ih hx
local instance cleanNN : AddCommMonoid {x:A//0≤x} where
  add := fun x y=>⟨x.val+y.val,sumNonneg x.property y.property⟩
  add_assoc := by intro x y z;apply Subtype.ext;exact add_assoc x.val y.val z.val
  zero := ⟨0,le_refl 0⟩
  zero_add := by intro x;apply Subtype.ext;exact zero_add x.val
  add_zero := by intro x;apply Subtype.ext;exact add_zero x.val
  nsmul := fun n x=>⟨n•x.val,scalarNonneg x.property n⟩
  nsmul_zero := by intro x;apply Subtype.ext;exact zero_nsmul x.val
  nsmul_succ := by intro n x;apply Subtype.ext;exact succ_nsmul x.val n
  add_comm := by intro x y;apply Subtype.ext;exact add_comm x.val y.val
local instance cleanNNPO : PartialOrder {x:A//0≤x} where
  le := fun x y=>x.val≤y.val
  lt := fun x y=>x.val<y.val
  le_refl := fun x=>o.le_refl x.val
  le_trans := fun x y z h k=>o.le_trans x.val y.val z.val h k
  lt_iff_le_not_ge := fun x y=>o.lt_iff_le_not_ge x.val y.val
  le_antisymm := fun x y h k=>Subtype.ext (o.le_antisymm x.val y.val h k)
theorem nonnegArch : Archimedean {x:A//0≤x} := ⟨by
  intro x y hy
  have hy': 0<y.val:=hy
  obtain ⟨n,hn⟩:=Archimedean.arch x.val hy'
  exact ⟨n,hn⟩⟩
end Peanlib.CloudNonnegArch
