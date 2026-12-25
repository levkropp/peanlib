import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import IntMagnitudeBridge
import MagnitudeReplay_d69b75d5a8f1971f
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem magnitude_auto_int_abs_le_one_iff : ∀ (x0:Int), (((iabs x0) ≤ (1:Int)) ↔ ((x0 = (0:Int)) ∨ ((x0 = (1:Int)) ∨ (x0 = (-(1:Int)))))) := by
  intro x0
  cases x0 with
  | ofNat m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_d69b75d5a8f1971f.exportedNegative 0
        have N0 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun p0 _ => no p0)
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun p1 _ => no ((stableIffBridge (signedLeBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absPos (Code.mk (0:Nat) (0:Nat)) (0:Nat) (natCode_correct (0:Nat)) N0) (natCode_correct 1)) (disjBridge (eqBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (natCode_correct (0:Nat)) (natCode_correct 0)) (disjBridge (eqBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (natCode_correct (0:Nat)) (natCode_correct 1)) (eqBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (1:Nat)) (natCode_correct (0:Nat)) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))) (fun h : ¬¬((iabs ((0:Nat):Int)) ≤ (1:Int)) => Decidable.byContradiction h) (fun h : ¬¬((((0:Nat):Int) = (0:Int)) ∨ ((((0:Nat):Int) = (1:Int)) ∨ (((0:Nat):Int) = (-(1:Int))))) => Decidable.byContradiction h)).mp p1)))
    | succ u0 =>
      cases u0 with
      | zero =>
          have H := Replay_magnitude_auto_d69b75d5a8f1971f.exportedNegative 0
          have N0 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (1:Nat)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no p2)))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no ((stableIffBridge (signedLeBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absPos (Code.mk (1:Nat) (0:Nat)) (1:Nat) (natCode_correct (1:Nat)) N0) (natCode_correct 1)) (disjBridge (eqBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (natCode_correct (1:Nat)) (natCode_correct 0)) (disjBridge (eqBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (natCode_correct (1:Nat)) (natCode_correct 1)) (eqBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (0:Nat) (1:Nat)) (natCode_correct (1:Nat)) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))) (fun h : ¬¬((iabs ((1:Nat):Int)) ≤ (1:Int)) => Decidable.byContradiction h) (fun h : ¬¬((((1:Nat):Int) = (0:Int)) ∨ ((((1:Nat):Int) = (1:Int)) ∨ (((1:Nat):Int) = (-(1:Int))))) => Decidable.byContradiction h)).mp p3)))))
      | succ k0 =>
          have H := Replay_magnitude_auto_d69b75d5a8f1971f.exportedNegative k0
          have N0 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + ((2:Nat) + k0)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun p6 _ => no p6)))))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun p7 _ => no ((stableIffBridge (signedLeBridge (Code.mk ((2:Nat) + k0) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((2:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N0) (natCode_correct 1)) (disjBridge (eqBridge (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 0)) (disjBridge (eqBridge (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (natCode_correct (Nat.succ (Nat.succ k0))) (natCode_correct 1)) (eqBridge (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (Code.mk (0:Nat) (1:Nat)) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))) (fun h : ¬¬((iabs ((Nat.succ (Nat.succ k0)):Int)) ≤ (1:Int)) => Decidable.byContradiction h) (fun h : ¬¬((((Nat.succ (Nat.succ k0)):Int) = (0:Int)) ∨ ((((Nat.succ (Nat.succ k0)):Int) = (1:Int)) ∨ (((Nat.succ (Nat.succ k0)):Int) = (-(1:Int))))) => Decidable.byContradiction h)).mp p7)))))))))
  | negSucc m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_d69b75d5a8f1971f.exportedNegative 0
        have N0 : ((0:Nat) + (1:Nat)) = ((1:Nat) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no p4)))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun p5 _ => no ((stableIffBridge (signedLeBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absNeg (Code.mk (0:Nat) (1:Nat)) (1:Nat) (neg_correct _ (natCode_correct (1:Nat))) N0) (natCode_correct 1)) (disjBridge (eqBridge (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (0:Nat)) (neg_correct _ (natCode_correct (1:Nat))) (natCode_correct 0)) (disjBridge (eqBridge (Code.mk (0:Nat) (1:Nat)) (Code.mk (1:Nat) (0:Nat)) (neg_correct _ (natCode_correct (1:Nat))) (natCode_correct 1)) (eqBridge (Code.mk (0:Nat) (1:Nat)) (Code.mk (0:Nat) (1:Nat)) (neg_correct _ (natCode_correct (1:Nat))) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))) (fun h : ¬¬((iabs (-((1:Nat):Int))) ≤ (1:Int)) => Decidable.byContradiction h) (fun h : ¬¬(((-((1:Nat):Int)) = (0:Int)) ∨ (((-((1:Nat):Int)) = (1:Int)) ∨ ((-((1:Nat):Int)) = (-(1:Int))))) => Decidable.byContradiction h)).mp p5)))))))
    | succ k0 =>
        have H := Replay_magnitude_auto_d69b75d5a8f1971f.exportedNegative k0
        have N0 : ((0:Nat) + ((2:Nat) + k0)) = ((Nat.succ (Nat.succ k0)) + (0:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun p8 _ => no p8)))))))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => tail7 (fun _ tail8 => no ((stableIffBridge (signedLeBridge (Code.mk ((2:Nat) + k0) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absNeg (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) ((2:Nat) + k0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) N0) (natCode_correct 1)) (disjBridge (eqBridge (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (Code.mk (0:Nat) (0:Nat)) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 0)) (disjBridge (eqBridge (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (Code.mk (1:Nat) (0:Nat)) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) (natCode_correct 1)) (eqBridge (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (Code.mk (0:Nat) (1:Nat)) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))) (fun h : ¬¬((iabs (-((Nat.succ (Nat.succ k0)):Int))) ≤ (1:Int)) => Decidable.byContradiction h) (fun h : ¬¬(((-((Nat.succ (Nat.succ k0)):Int)) = (0:Int)) ∨ (((-((Nat.succ (Nat.succ k0)):Int)) = (1:Int)) ∨ ((-((Nat.succ (Nat.succ k0)):Int)) = (-(1:Int))))) => Decidable.byContradiction h)).mp tail8))))))))))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_le_one_iff
  let t ← getConstInfo ``Peanlib.SignedMagnitude.magnitude_auto_int_abs_le_one_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.abs_le_one_iff"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.magnitude_auto_int_abs_le_one_iff
  unless ax.isEmpty do throwError "Axioms in Int.abs_le_one_iff: {ax}"
  logInfo "exact zero-axiom: Int.abs_le_one_iff"
