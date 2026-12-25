import IntCongrBridge
import ModeqReplay_846e09cf588d33d9
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_sub_left (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq x0 x1 x2) → (Int.ModEq x0 (x3 - x1) (x3 - x2))) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (encode x0) (rawAdd (encode x3) (rawNeg (encode x1))) (rawAdd (encode x3) (rawNeg (encode x2))) (decode_encode x0) (add_correct (encode x3) (rawNeg (encode x1)) (decode_encode x3) (neg_correct (encode x1) (decode_encode x1))) (add_correct (encode x3) (rawNeg (encode x2)) (decode_encode x3) (neg_correct (encode x2) (decode_encode x2))))).mp (Replay_modeq_auto_846e09cf588d33d9.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.sub_left
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.sub_left"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_left
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.sub_left: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.sub_left"
