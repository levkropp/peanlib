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
import AbsSubReplay_3440ec7eaeb2a811
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem abssub_auto_int_tonat_lt_of_ne_zero (x:Int) (m:Nat) : m≠0 → (x.toNat<m ↔ x<(m:Int)) := by
  intro hm
  cases x with
  | ofNat a =>
    have H := Replay_abssub_auto_3440ec7eaeb2a811.exportedNegative a m hm
    have left := negLeIff a.succ m
    have right := ltBridge (natCode a) (natCode m) (natCode_correct a) (natCode_correct m)
    apply Decidable.byContradiction
    intro no
    exact H (fun f _ => no ((stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp f))
  | negSucc a =>
    have H := Replay_abssub_auto_3440ec7eaeb2a811.exportedNegative a m hm
    have left := negLeIff 1 m
    have right := ltBridge (rawNeg (natCode (a+1))) (natCode m) (Peanis.Analysis.Difference.neg a) (natCode_correct m)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f => no ((stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp f))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.toNat_lt_of_ne_zero
  let t ← getConstInfo ``Peanlib.SignedMagnitude.abssub_auto_int_tonat_lt_of_ne_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.toNat_lt_of_ne_zero"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.abssub_auto_int_tonat_lt_of_ne_zero
  unless ax.isEmpty do throwError "Axioms in Int.toNat_lt_of_ne_zero: {ax}"
  logInfo "exact zero-axiom: Int.toNat_lt_of_ne_zero"
