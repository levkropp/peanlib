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
import MagnitudeReplay_30b48af008f2ff4e
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem magnitude_auto_int_tonat_pred_coe_of_pos : ∀ (x0:Int), (((0:Int) < x0) → ((Int.ofNat ((Int.toNat x0) - (1:Nat))) = (x0 - (1:Int)))) := by
  intro x0
  cases x0 with
  | ofNat m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_30b48af008f2ff4e.exportedNegative 0
        have noAnte : ¬ ((0:Int) < ((0:Nat):Int)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun p0 _ => no ((not_congr (ltBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (natCode_correct 0) (natCode_correct (0:Nat)))).mp p0))
        exact fun h => False.elim (noAnte h)
    | succ u0 =>
      cases u0 with
      | zero =>
          have H := Replay_magnitude_auto_30b48af008f2ff4e.exportedNegative 0
          have N0 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (1:Nat)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun p1 _ => no p1))
          have N1 : ((1:Nat) + (0:Nat)) = (1:Nat) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no p2)))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no ((congrImp (ltBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (natCode_correct 0) (natCode_correct (1:Nat))) (eqBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk ((1:Nat) + (0:Nat)) ((0:Nat) + (1:Nat))) (natCastVal ((Int.toNat ((1:Nat):Int)) - (1:Nat)) (tsubPos (Int.toNat ((1:Nat):Int)) (1:Nat) (toNatPos (Code.mk (1:Nat) (0:Nat)) (1:Nat) (natCode_correct (1:Nat)) N0) rfl N1)) (add_correct (Code.mk (1:Nat) (0:Nat)) (rawNeg (Code.mk (1:Nat) (0:Nat))) (natCode_correct (1:Nat)) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))).mp p3)))))
      | succ k0 =>
          have H := Replay_magnitude_auto_30b48af008f2ff4e.exportedNegative k0
          have N0 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + ((2:Nat) + k0)) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun p5 _ => no p5))))))
          have N1 : ((1:Nat) + ((1:Nat) + k0)) = ((2:Nat) + k0) := by
            apply Decidable.byContradiction
            intro no
            exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun p6 _ => no p6)))))))
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun p7 _ => no ((congrImp (ltBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (natCode_correct 0) (natCode_correct (Nat.succ (Nat.succ k0)))) (eqBridge (Code.mk ((1:Nat) + k0) (0:Nat)) (Code.mk ((Nat.succ (Nat.succ k0)) + (0:Nat)) ((0:Nat) + (1:Nat))) (natCastVal ((Int.toNat ((Nat.succ (Nat.succ k0)):Int)) - (1:Nat)) (tsubPos (Int.toNat ((Nat.succ (Nat.succ k0)):Int)) (1:Nat) (toNatPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((2:Nat) + k0) (natCode_correct (Nat.succ (Nat.succ k0))) N0) rfl N1)) (add_correct (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (rawNeg (Code.mk (1:Nat) (0:Nat))) (natCode_correct (Nat.succ (Nat.succ k0))) (neg_correct (Code.mk (1:Nat) (0:Nat)) (natCode_correct 1))))).mp p7)))))))))
  | negSucc m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_30b48af008f2ff4e.exportedNegative 0
        have noAnte : ¬ ((0:Int) < (-((1:Nat):Int))) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no ((not_congr (ltBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (1:Nat)) (natCode_correct 0) (neg_correct _ (natCode_correct (1:Nat))))).mp p4))))))
        exact fun h => False.elim (noAnte h)
    | succ k0 =>
        have H := Replay_magnitude_auto_30b48af008f2ff4e.exportedNegative k0
        have noAnte : ¬ ((0:Int) < (-((Nat.succ (Nat.succ k0)):Int))) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => tail4 (fun _ tail5 => tail5 (fun _ tail6 => tail6 (fun _ tail7 => no ((not_congr (ltBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (Nat.succ (Nat.succ k0))) (natCode_correct 0) (neg_correct _ (natCode_correct (Nat.succ (Nat.succ k0)))))).mp tail7)))))))))
        exact fun h => False.elim (noAnte h)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.toNat_pred_coe_of_pos
  let t ← getConstInfo ``Peanlib.SignedMagnitude.magnitude_auto_int_tonat_pred_coe_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.toNat_pred_coe_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.magnitude_auto_int_tonat_pred_coe_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.toNat_pred_coe_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.toNat_pred_coe_of_pos"
