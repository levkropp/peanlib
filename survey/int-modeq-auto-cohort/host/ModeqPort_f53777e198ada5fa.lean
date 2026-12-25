import IntCongrBridge
import ModeqReplay_f53777e198ada5fa
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_symm (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 x1 x2) → (Int.ModEq x0 x2 x1)) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (encode x0) (encode x2) (encode x1) (decode_encode x0) (decode_encode x2) (decode_encode x1))).mp (Replay_modeq_auto_f53777e198ada5fa.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.symm
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_symm
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.symm"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_symm
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.symm: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.symm"
