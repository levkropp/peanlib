import IntScalarSupport
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem natCast_dvd {n:Int} {m:Nat} : Int.ofNat m∣n↔m∣n.natAbs :=
  dvdMagnitudeViaPA Replay_modeq_auto_0c884883ada34103.exportedNegative (Int.ofNat m) n
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_dvd
  let t ← getConstInfo ``Peanlib.IntScalarPort.natCast_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_dvd"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.natCast_dvd
  unless ax.isEmpty do throwError "Axioms in Int.natCast_dvd: {ax}"
  logInfo "exact zero-axiom: Int.natCast_dvd"
