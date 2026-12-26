import Arithmetic
import RatFloorSupport
import NNRatDivisionExtras
import NNRatSignedCrossSupport
import RatSquareSupport
import Mathlib.Data.Rat.NatSqrt.Defs
namespace Peanlib.RatSqrtApprox
open Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatNormalizeBridge Peanlib.NNRatDivisionExtras Peanlib.RatProductBridge Peanlib.RatOrderBridge Peanlib.NNRatSignedCrossSupport Peanlib.RatFloorSupport Peanlib.RatSquareSupport
set_option linter.deprecated false
set_option linter.unusedVariables false
theorem nonneg (x p : Nat) : rle rzero (rdiv Replay.arithmetic.1 (rnat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (rnat p)) := by
  change rle rzero (rdiv Replay.arithmetic.1 (rint (Int.ofNat (Nat.sqrt (Nat.mul x (Nat.pow p 2))))) (rint (Int.ofNat p)))
  rw [rdivInt Replay.arithmetic.1 (Int.ofNat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (Int.ofNat p)]
  change rle rzero (normSigned (Int.ofNat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) p)
  rw [normSignedNat]
  exact normNonneg _ _
end Peanlib.RatSqrtApprox
#print axioms Peanlib.RatSqrtApprox.nonneg
