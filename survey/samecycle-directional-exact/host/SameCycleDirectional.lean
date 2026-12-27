-- DRAFT: independent full actual directional source gates mandatory.
import CycleDomainTransport
open Peanlib.SameCycleCore Peanlib.SameCycleTransport Peanlib.CycleDomainCore Peanlib.CycleDomainTransport
namespace Peanlib.SameCycleDirectional
universe u v
variable {A:Type u}{B:Type v}{f g:Equiv.Perm A}{x y:A}
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exact_SameCycle_of_apply_left : sameCF f (f.toFun x) y→sameCF f x y :=
  exact_sameCycle_apply_left.mp

theorem exact_SameCycle_apply_left : sameCF f x y→sameCF f (f.toFun x) y :=
  exact_sameCycle_apply_left.mpr

theorem exact_SameCycle_of_apply_right : sameCF f x (f.toFun y)→sameCF f x y :=
  exact_sameCycle_apply_right.mp

theorem exact_SameCycle_apply_right : sameCF f x y→sameCF f x (f.toFun y) :=
  exact_sameCycle_apply_right.mpr

theorem exact_SameCycle_of_symm_apply_left : sameCF f (f.invFun x) y→sameCF f x y :=
  exact_sameCycle_symm_apply_left.mp

theorem exact_SameCycle_symm_apply_left : sameCF f x y→sameCF f (f.invFun x) y :=
  exact_sameCycle_symm_apply_left.mpr

theorem exact_SameCycle_of_symm_apply_right : sameCF f x (f.invFun y)→sameCF f x y :=
  exact_sameCycle_symm_apply_right.mp

theorem exact_SameCycle_symm_apply_right : sameCF f x y→sameCF f x (f.invFun y) :=
  exact_sameCycle_symm_apply_right.mpr

theorem exact_SameCycle_of_pow_left {n:Nat}: sameCF f ((powCF f n).toFun x) y→sameCF f x y :=
  exact_sameCycle_pow_left.mp

theorem exact_SameCycle_pow_left {n:Nat}: sameCF f x y→sameCF f ((powCF f n).toFun x) y :=
  exact_sameCycle_pow_left.mpr

theorem exact_SameCycle_of_pow_right {n:Nat}: sameCF f x ((powCF f n).toFun y)→sameCF f x y :=
  exact_sameCycle_pow_right.mp

theorem exact_SameCycle_pow_right {n:Nat}: sameCF f x y→sameCF f x ((powCF f n).toFun y) :=
  exact_sameCycle_pow_right.mpr

theorem exact_SameCycle_of_zpow_left {n:Int}: sameCF f ((zpowCF f n).toFun x) y→sameCF f x y :=
  exact_sameCycle_zpow_left.mp

theorem exact_SameCycle_zpow_left {n:Int}: sameCF f x y→sameCF f ((zpowCF f n).toFun x) y :=
  exact_sameCycle_zpow_left.mpr

theorem exact_SameCycle_of_zpow_right {n:Int}: sameCF f x ((zpowCF f n).toFun y)→sameCF f x y :=
  exact_sameCycle_zpow_right.mp

theorem exact_SameCycle_zpow_right {n:Int}: sameCF f x y→sameCF f x ((zpowCF f n).toFun y) :=
  exact_sameCycle_zpow_right.mpr

theorem exact_SameCycle_of_inv : sameCF (invCF f) x y→sameCF f x y :=
  exact_sameCycle_inv.mp

theorem exact_SameCycle_inv : sameCF f x y→sameCF (invCF f) x y :=
  exact_sameCycle_inv.mpr

theorem exact_SameCycle_subtypePerm {p:A→Prop}{h:∀ x,p (f.toFun x)↔p x}{x y:Subtype p}:
    sameCF f x.val y.val→sameCF (subtypeCF f h) x y :=
  exact_sameCycle_subtypePerm.mpr

theorem exact_SameCycle_extendDomain {p:B→Prop}[DecidablePred p]{e:A≃Subtype p}:
    sameCF g x y→sameCF (extendCF g e) (e.toFun x).val (e.toFun y).val :=
  exact_sameCycle_extendDomain.mpr

end Peanlib.SameCycleDirectional
