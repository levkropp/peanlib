import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem natAbs_eq_iff_associated {a b:Int} : a.natAbs=b.natAbs↔associatedI a b :=
  associatedMagEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative a b
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_eq_iff_associated
  let t ← getConstInfo ``Peanlib.IntUnitPort.natAbs_eq_iff_associated
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_eq_iff_associated"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.natAbs_eq_iff_associated
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_eq_iff_associated: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_eq_iff_associated"
