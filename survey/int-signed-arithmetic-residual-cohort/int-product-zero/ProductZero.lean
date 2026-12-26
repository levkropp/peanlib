import Replay
import NNRatSignedNormalizeSupport
import Mathlib.Data.Int.Order.Basic
namespace Peanlib.IntProductZero
open Peanlib.RatCoreBridge Peanlib.RatSignedNormalizeBridge
set_option linter.auxLemma false

theorem zero_or_zero {a b : Int} (h : a*b=0) : a=0∨b=0 := by
  by_cases ha : a=0
  · exact Or.inl ha
  · by_cases hb : b=0
    · exact Or.inr hb
    · have H := Replay.exportedNegative a.natAbs b.natAbs
        (fun e => ha (natAbsZero e)) (fun e => hb (natAbsZero e))
      have zero : a.natAbs*b.natAbs=0 := (absMul a b).symm.trans (congrArg Int.natAbs h)
      exact False.elim (H zero)
end Peanlib.IntProductZero
#print axioms Peanlib.IntProductZero.zero_or_zero
