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
import AbsModReplay_bbf7e727cefcfb18
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absmod_auto_int_abs_modeq_two : ∀ (a:Int), Int.ModEq 2 (iabs a) a := by
  intro a
  rw [iabsMagnitude]
  cases a with
  | ofNat m =>
    have H := Replay_absmod_auto_bbf7e727cefcfb18.exportedNegative m
    apply Decidable.byContradiction
    intro no
    exact H (fun p _ => no ((modEqBridge (natCode 2) (natCode m) (natCode m) (natCode_correct 2) (natCode_correct m) (natCode_correct m)).mp p))
  | negSucc m =>
    have H := Replay_absmod_auto_bbf7e727cefcfb18.exportedNegative (m+1)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ p => no ((modEqBridge (natCode 2) (natCode (m+1)) (rawNeg (natCode (m+1))) (natCode_correct 2) (natCode_correct _) (Peanis.Analysis.Difference.neg m)).mp p))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_modEq_two
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absmod_auto_int_abs_modeq_two
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.abs_modEq_two"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absmod_auto_int_abs_modeq_two
  unless ax.isEmpty do throwError "Axioms in Int.abs_modEq_two: {ax}"
  logInfo "exact zero-axiom: Int.abs_modEq_two"
