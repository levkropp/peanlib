import IntScalarSupport
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem dvd_natCast {m:Int} {n:Nat} : m∣Int.ofNat n↔m.natAbs∣n :=
  dvdMagnitudeViaPA Replay_modeq_auto_0c884883ada34103.exportedNegative m (Int.ofNat n)
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_natCast
  let t ← getConstInfo ``Peanlib.IntScalarPort.dvd_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.dvd_natCast"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.dvd_natCast
  unless ax.isEmpty do throwError "Axioms in Int.dvd_natCast: {ax}"
  logInfo "exact zero-axiom: Int.dvd_natCast"
