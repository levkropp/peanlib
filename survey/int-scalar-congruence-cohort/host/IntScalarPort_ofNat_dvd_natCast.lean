import IntScalarSupport
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem ofNat_dvd_natCast {x y:Nat} : Int.ofNat x∣Int.ofNat y ↔ x∣y :=
  dvdMagnitudeViaPA Replay_modeq_auto_0c884883ada34103.exportedNegative (Int.ofNat x) (Int.ofNat y)
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ofNat_dvd_natCast
  let t ← getConstInfo ``Peanlib.IntScalarPort.ofNat_dvd_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ofNat_dvd_natCast"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.ofNat_dvd_natCast
  unless ax.isEmpty do throwError "Axioms in Int.ofNat_dvd_natCast: {ax}"
  logInfo "exact zero-axiom: Int.ofNat_dvd_natCast"
