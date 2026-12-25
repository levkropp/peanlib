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
import MagnitudeReplay_51b03d92358da8c8
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem magnitude_auto_int_abs_natcast : ∀ (x0:Nat), ((iabs (Int.ofNat x0)) = (Int.ofNat x0)) := by
  intro x0
  cases x0 with
  | zero =>
      have H := Replay_magnitude_auto_51b03d92358da8c8.exportedNegative 0
      have N0 : ((0:Nat) + (0:Nat)) = ((0:Nat) + (0:Nat)) := by
        apply Decidable.byContradiction
        intro no
        exact H (fun p0 _ => no p0)
      apply Decidable.byContradiction
      intro no
      exact H (fun _ tail0 => tail0 (fun p1 _ => no ((eqBridge (Code.mk (0:Nat) (0:Nat)) (Code.mk (0:Nat) (0:Nat)) (absPos (Code.mk (0:Nat) (0:Nat)) (0:Nat) (natCastVal (0:Nat) rfl) N0) (natCastVal (0:Nat) rfl)).mp p1)))
  | succ m0 =>
    cases m0 with
    | zero =>
        have H := Replay_magnitude_auto_51b03d92358da8c8.exportedNegative 0
        have N0 : ((1:Nat) + (0:Nat)) = ((0:Nat) + (1:Nat)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun p2 _ => no p2)))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun p3 _ => no ((eqBridge (Code.mk (1:Nat) (0:Nat)) (Code.mk (1:Nat) (0:Nat)) (absPos (Code.mk (1:Nat) (0:Nat)) (1:Nat) (natCastVal (1:Nat) rfl) N0) (natCastVal (1:Nat) rfl)).mp p3)))))
    | succ k0 =>
        have H := Replay_magnitude_auto_51b03d92358da8c8.exportedNegative k0
        have N0 : ((Nat.succ (Nat.succ k0)) + (0:Nat)) = ((0:Nat) + ((2:Nat) + k0)) := by
          apply Decidable.byContradiction
          intro no
          exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun p4 _ => no p4)))))
        apply Decidable.byContradiction
        intro no
        exact H (fun _ tail0 => tail0 (fun _ tail1 => tail1 (fun _ tail2 => tail2 (fun _ tail3 => tail3 (fun _ tail4 => no ((eqBridge (Code.mk ((2:Nat) + k0) (0:Nat)) (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) (absPos (Code.mk (Nat.succ (Nat.succ k0)) (0:Nat)) ((2:Nat) + k0) (natCastVal (Nat.succ (Nat.succ k0)) rfl) N0) (natCastVal (Nat.succ (Nat.succ k0)) rfl)).mp tail4))))))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_natCast
  let t ← getConstInfo ``Peanlib.SignedMagnitude.magnitude_auto_int_abs_natcast
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.abs_natCast"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.magnitude_auto_int_abs_natcast
  unless ax.isEmpty do throwError "Axioms in Int.abs_natCast: {ax}"
  logInfo "exact zero-axiom: Int.abs_natCast"
