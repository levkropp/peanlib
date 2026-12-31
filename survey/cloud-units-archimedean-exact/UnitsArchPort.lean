import WordPort
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudUnitsArch
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
variable {M:Type u} [g:CommMonoid M] [o:PartialOrder M] [MulArchimedean M]
local instance (priority:=4000) cleanM : Monoid M := g.toMonoid
local instance (priority:=4000) cleanPre : Preorder M := o.toPreorder
local instance (priority:=4000) cleanLE : LE M := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT M := o.toPreorder.toLT
private theorem invPow (a:Mˣ) (n:Nat) : a.val^n*a.inv^n=1 := by
  refine propagate (fun n=>a.val^n*a.inv^n=1) ?_ ?_ n
  · rw [pow_zero,pow_zero,mul_one]
  · intro k ih
    rw [pow_succ,pow_succ]
    calc
      (a.val^k*a.val)*(a.inv^k*a.inv) = (a.val^k*a.inv^k)*(a.val*a.inv) := by
        rw [mul_assoc,←mul_assoc a.val (a.inv^k) a.inv,mul_comm a.val (a.inv^k),mul_assoc (a.inv^k) a.val a.inv,←mul_assoc]
      _ = 1 := by rw [ih,a.val_inv,mul_one]
private def unitPow (n:Nat) (a:Mˣ) : Mˣ :=
  ⟨a.val^n,a.inv^n,invPow a n, (mul_comm _ _).trans (invPow a n)⟩
local instance cleanU : CommMonoid Mˣ where
  mul := fun a b => a*b
  one := 1
  mul_assoc := fun a b c => Units.ext (mul_assoc a.val b.val c.val)
  one_mul := fun a=>Units.ext (one_mul a.val)
  mul_one := fun a=>Units.ext (mul_one a.val)
  npow := unitPow
  npow_zero := fun a=>Units.ext (pow_zero a.val)
  npow_succ := fun n a=>Units.ext (pow_succ a.val n)
  mul_comm := fun a b=>Units.ext (mul_comm a.val b.val)
local instance cleanUO : PartialOrder Mˣ where
  le := fun x y=>x.val≤y.val
  lt := fun x y=>x.val<y.val
  le_refl := fun x=>o.le_refl x.val
  le_trans := fun x y z h k=>o.le_trans x.val y.val z.val h k
  lt_iff_le_not_ge := fun x y=>o.lt_iff_le_not_ge x.val y.val
  le_antisymm := fun x y h k=>Units.ext (o.le_antisymm x.val y.val h k)
theorem unitArch : MulArchimedean Mˣ := ⟨by
  intro x y hy
  have hy': 1<y.val:=hy
  obtain ⟨n,hn⟩:=MulArchimedean.arch x.val hy'
  exact ⟨n,hn⟩⟩
end Peanlib.CloudUnitsArch
namespace Peanlib.CloudAddUnitsArch
set_option linter.unusedSectionVars false
open Peanlib.CloudNatCastMapPrime
universe u
variable {M:Type u} [g:AddCommMonoid M] [o:PartialOrder M] [Archimedean M]
local instance (priority:=4000) cleanM : AddMonoid M := g.toAddMonoid
local instance (priority:=4000) cleanPre : Preorder M := o.toPreorder
local instance (priority:=4000) cleanLE : LE M := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT M := o.toPreorder.toLT
private theorem negSMul (a:AddUnits M) (n:Nat) : n•a.val+n•a.neg=0 := by
  refine propagate (fun n=>n•a.val+n•a.neg=0) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,add_zero]
  · intro k ih
    rw [succ_nsmul,succ_nsmul]
    calc
      (k•a.val+a.val)+(k•a.neg+a.neg) = (k•a.val+k•a.neg)+(a.val+a.neg) := by
        rw [add_assoc,←add_assoc a.val (k•a.neg) a.neg,add_comm a.val (k•a.neg),add_assoc (k•a.neg) a.val a.neg,←add_assoc]
      _ = 0 := by rw [ih,a.val_neg,add_zero]
private def unitSMul (n:Nat) (a:AddUnits M) : AddUnits M :=
  ⟨n•a.val,n•a.neg,negSMul a n, (add_comm _ _).trans (negSMul a n)⟩
local instance cleanU : AddCommMonoid (AddUnits M) where
  add := fun a b => a+b
  zero := 0
  add_assoc := fun a b c => AddUnits.ext (add_assoc a.val b.val c.val)
  zero_add := fun a=>AddUnits.ext (zero_add a.val)
  add_zero := fun a=>AddUnits.ext (add_zero a.val)
  nsmul := unitSMul
  nsmul_zero := fun a=>AddUnits.ext (zero_nsmul a.val)
  nsmul_succ := fun n a=>AddUnits.ext (succ_nsmul a.val n)
  add_comm := fun a b=>AddUnits.ext (add_comm a.val b.val)
local instance cleanUO : PartialOrder (AddUnits M) where
  le := fun x y=>x.val≤y.val
  lt := fun x y=>x.val<y.val
  le_refl := fun x=>o.le_refl x.val
  le_trans := fun x y z h k=>o.le_trans x.val y.val z.val h k
  lt_iff_le_not_ge := fun x y=>o.lt_iff_le_not_ge x.val y.val
  le_antisymm := fun x y h k=>AddUnits.ext (o.le_antisymm x.val y.val h k)
theorem addUnitArch : Archimedean (AddUnits M) := ⟨by
  intro x y hy
  have hy': 0<y.val:=hy
  obtain ⟨n,hn⟩:=Archimedean.arch x.val hy'
  exact ⟨n,hn⟩⟩
end Peanlib.CloudAddUnitsArch
