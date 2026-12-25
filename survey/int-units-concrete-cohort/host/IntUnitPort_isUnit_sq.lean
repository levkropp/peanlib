import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem isUnit_sq {a:Int} (h:iUnit a) : Int.pow a 2=1 :=
  intUnitSqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative h
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_sq
  let t ← getConstInfo ``Peanlib.IntUnitPort.isUnit_sq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_sq"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.isUnit_sq
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_sq: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_sq"
