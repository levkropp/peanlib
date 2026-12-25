import IntDivGraph
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Int.Even
import ParityReplay_2cb428c759281d5d
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem parity_auto_int_one_emod_two : (1:Int)%2=1 := by
  exact congrArg Int.ofNat (Replay_parity_auto_2cb428c759281d5d.exportedNegative (1/2:Nat) (1%2:Nat) (Peanlib.Compare.splitNat (Nat.succ_pos 1) 1))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.one_emod_two
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_one_emod_two
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.one_emod_two"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_one_emod_two
  unless ax.isEmpty do throwError "Axioms in Int.one_emod_two: {ax}"
  logInfo "exact zero-axiom: Int.one_emod_two"
