import PellNonsquareIffSupport
import PellNonsquareIffFormal
import Mathlib.NumberTheory.Pell
import Lean.Util.CollectAxioms
namespace Peanlib.PellNonsquareIffExact
open Peanlib.PellNonsquare Peanlib.PellNonsquareIff
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : Full := Peanlib.PellNonsquareIffFormal.exportedNegative
theorem exactPellIff : ∀ {d:Int}, Int.lt 0 d → (RawSol d ↔ ¬CleanSquare d) := @exactIff checked
end Peanlib.PellNonsquareIffExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pell.exists_iff_not_isSquare
  let proof := `Peanlib.PellNonsquareIffExact.exactPellIff
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellNonsquareIffExact.checked
#print axioms Peanlib.PellNonsquareIffExact.exactPellIff
