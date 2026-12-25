import IntScalarSupport
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem natCast_dvd_ofNat {x y:Nat} : Int.ofNat x∣Int.ofNat y ↔ x∣y :=
  dvdMagnitudeViaPA Replay_modeq_auto_0c884883ada34103.exportedNegative (Int.ofNat x) (Int.ofNat y)
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_dvd_ofNat
  let t ← getConstInfo ``Peanlib.IntScalarPort.natCast_dvd_ofNat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_dvd_ofNat"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.natCast_dvd_ofNat
  unless ax.isEmpty do throwError "Axioms in Int.natCast_dvd_ofNat: {ax}"
  logInfo "exact zero-axiom: Int.natCast_dvd_ofNat"
