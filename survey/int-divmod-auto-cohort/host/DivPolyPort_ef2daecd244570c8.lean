import Mathlib.Data.Int.DivMod
import IntDivGraph
import DivPolyReplay_ef2daecd244570c8
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_emod_eq_sub_self_emod (x0:Int) (x1:Int) : ((x0 % x1) = ((x0 - x1) % x1)) := by

  exact (modEqBridge (encode x1) (encode x0) (rawAdd (encode x0) (rawNeg (encode x1))) (decode_encode x1) (decode_encode x0) (add_correct (encode x0) (rawNeg (encode x1)) (decode_encode x0) (neg_correct (encode x1) (decode_encode x1)))).mp (Replay_divpoly_auto_ef2daecd244570c8.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg )
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_eq_sub_self_emod
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_emod_eq_sub_self_emod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_eq_sub_self_emod"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_emod_eq_sub_self_emod
  unless ax.isEmpty do throwError "Axioms in Int.emod_eq_sub_self_emod: {ax}"
  logInfo "exact zero-axiom: Int.emod_eq_sub_self_emod"
