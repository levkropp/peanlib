import PellNonsquareSupport
import PellNonsquareFormal
import Mathlib.NumberTheory.Pell
import Lean.Util.CollectAxioms
namespace Peanlib.PellNonsquareExact
open Peanlib.PellNonsquare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : Cert := Peanlib.PellNonsquareFormal.exportedNegative
theorem exactPell : ∀ {d:Int}, Int.lt 0 d → ¬CleanSquare d →
    ∃ x y : Int, Int.pow x 2-d*Int.pow y 2=1 ∧ y≠0 := exact checked
end Peanlib.PellNonsquareExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pell.exists_of_not_isSquare
  let proof := `Peanlib.PellNonsquareExact.exactPell
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellNonsquareExact.checked
#print axioms Peanlib.PellNonsquareExact.exactPell
