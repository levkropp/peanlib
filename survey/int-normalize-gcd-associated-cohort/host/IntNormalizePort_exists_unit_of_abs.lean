import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem exists_unit_of_abs (a:Int) : ∃ (u:Int) (_h:iUnit u),Int.ofNat a.natAbs=u*a :=
  by
    obtain ⟨u,hu,he⟩:=existsUnitAbsCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative a
    exact ⟨u,hu,he⟩
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_unit_of_abs
  let t ← getConstInfo ``Peanlib.IntNormalizePort.exists_unit_of_abs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.exists_unit_of_abs"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.exists_unit_of_abs
  unless ax.isEmpty do throwError "Axioms in Int.exists_unit_of_abs: {ax}"
  logInfo "exact zero-axiom: Int.exists_unit_of_abs"
