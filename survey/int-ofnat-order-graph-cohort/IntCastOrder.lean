import Arithmetic
import NNRatOrderSupport
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
namespace Peanlib.IntCastOrder
open Peanlib.RatOrderBridge
set_option linter.auxLemma false

theorem cast_le_of_le {a b : Nat} (h : a≤b) : Int.ofNat a≤Int.ofNat b :=
  (signedLe (Int.ofNat a) (Int.ofNat b)).mpr (Replay.arithmetic.1 a b h)

theorem le_of_cast_le {a b : Nat} (h : Int.ofNat a≤Int.ofNat b) : a≤b :=
  Replay.arithmetic.2.1 a b ((signedLe _ _).mp h)

theorem cast_lt_of_lt {a b : Nat} (h : a<b) : Int.ofNat a<Int.ofNat b :=
  (signedLt (Int.ofNat a) (Int.ofNat b)).mpr (Replay.arithmetic.2.2.1 a b h)

theorem lt_of_cast_lt {a b : Nat} (h : Int.ofNat a<Int.ofNat b) : a<b :=
  Replay.arithmetic.2.2.2 a b ((signedLt _ _).mp h)

theorem cast_covBy {a b : Nat} (h : CovBy a b) : CovBy (Int.ofNat a) (Int.ofNat b) := by
  refine ⟨cast_lt_of_lt h.1,?_⟩
  intro z haz hzb
  cases z with
  | ofNat k => exact h.2 (lt_of_cast_lt haz) (lt_of_cast_lt hzb)
  | negSucc k =>
    have bad := (signedLt (Int.ofNat a) (Int.negSucc k)).mp haz
    change a+(k+1)<0+0 at bad
    exact Nat.not_lt_zero _ bad
end Peanlib.IntCastOrder
#print axioms Peanlib.IntCastOrder.cast_le_of_le
#print axioms Peanlib.IntCastOrder.le_of_cast_le
#print axioms Peanlib.IntCastOrder.cast_lt_of_lt
#print axioms Peanlib.IntCastOrder.lt_of_cast_lt
#print axioms Peanlib.IntCastOrder.cast_covBy
