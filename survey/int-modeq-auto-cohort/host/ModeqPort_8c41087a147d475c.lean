import IntCongrBridge
import ModeqReplay_8c41087a147d475c
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_refl (x0:Int) (x1:Int) : (Int.ModEq x0 x1 x1) := by
  exact (modEqBridge (encode x0) (encode x1) (encode x1) (decode_encode x0) (decode_encode x1) (decode_encode x1)).mp (Replay_modeq_auto_8c41087a147d475c.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)

theorem modeq_auto_int_modeq_rfl (x0:Int) (x1:Int) : (Int.ModEq x0 x1 x1) := by
  exact (modEqBridge (encode x0) (encode x1) (encode x1) (decode_encode x0) (decode_encode x1) (decode_encode x1)).mp (Replay_modeq_auto_8c41087a147d475c.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.refl
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_refl
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.refl"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_refl
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.refl: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.refl"
  let s ← getConstInfo ``Int.ModEq.rfl
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_rfl
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.rfl"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_rfl
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.rfl: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.rfl"
