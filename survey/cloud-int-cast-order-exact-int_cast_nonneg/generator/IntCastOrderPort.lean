-- Signed order gap and finite-prefix transport from the independently checked joint PA certificate.
import IntCastArithmeticPort
import NatCastOrderPort
import SignedGapPAHost
import Mathlib.Algebra.Order.Ring.Cast
namespace Peanlib.CloudIntCastOrder
open Peanlib.CloudIntCastArithmetic
universe u
local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R : Type u} [g : AddGroupWithOne R] : Zero R :=
  g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance cleanSub {R : Type u} [g : AddGroupWithOne R] : Sub R :=
  g.toAddGroup.toSubNegMonoid.toSub
section Ordered
variable {R : Type u} [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R]
  [ZeroLEOneClass R]

-- SignedGapPAHost exposes the existing actual PA checked exactLE/LT bridge
-- under separate module/namespace (see README for no-renaming-old-receipt rule).
-- Every signed order comparison uses the finite native cast trace and the
-- complete checked PA finite signed gap, not source theorem reflexivity.
theorem monoInt : ∀ {a b : Int}, Int.le a b → (a : R) ≤ (b : R) := by
  intro a b h
  refine Peanlib.SignedGapPAHost.elimLE h ?_
  intro k hk
  have e : (a : R)+(k : R)=(b : R) := by
    calc
      (a : R)+(k : R) = ((Int.add a (Int.ofNat k) : Int) : R) := by
        rw [show Int.add a (Int.ofNat k)=a+Int.ofNat k from rfl,iAdd,ofNatCF]
      _ = (b : R) := congrArg (Int.cast : Int→R) hk
  rw [←e]
  exact le_add_of_nonneg_right (Peanlib.CloudNatCastOrder.castNonneg k)

theorem nonnegInt : ∀ {n : Int}, Int.le (Int.ofNat 0) n → (0 : R)≤n := by
  intro n h
  have q := (monoInt (R:=R)) h
  rw [iZero] at q
  exact q


end Ordered
end Peanlib.CloudIntCastOrder
#print axioms Peanlib.CloudIntCastOrder.monoInt
#print axioms Peanlib.CloudIntCastOrder.nonnegInt
