import PellMinimumSupport
import PellMinimumFormal
import Lean.Util.CollectAxioms
namespace Peanlib.PellMinimumExact
open Peanlib.PellMinimum Peanlib.PellNonsquare Peanlib.CheckedPell
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : Peanlib.PellMinimum.Cert := Peanlib.PellMinimumFormal.exportedNegative
theorem exactFund : ∀ {d:Int}, Int.lt 0 d → ¬CleanSquare d →
    ∃ a:Peanlib.CheckedPell.Sol d,Fund a := fundamental checked
theorem exactPos : ∀ {d:Int}, Int.lt 0 d → ¬CleanSquare d →
    ∃ a:Peanlib.CheckedPell.Sol d,Int.lt 1 (sx a) ∧ Int.lt 0 (sy a) := positive checked
theorem exactNontrivial : ∀ {d:Int}, Int.lt 0 d → ¬CleanSquare d →
    ∃ a:Peanlib.CheckedPell.Sol d,a≠trivial d ∧ a≠negTrivial d := nontrivial checked
end Peanlib.PellMinimumExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.IsFundamental.exists_of_not_isSquare,`Peanlib.PellMinimumExact.exactFund),(`Pell.Solution₁.exists_pos_of_not_isSquare,`Peanlib.PellMinimumExact.exactPos),(`Pell.Solution₁.exists_nontrivial_of_not_isSquare,`Peanlib.PellMinimumExact.exactNontrivial)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch: {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellMinimumExact.checked
#print axioms Peanlib.PellMinimumExact.exactFund
#print axioms Peanlib.PellMinimumExact.exactPos
#print axioms Peanlib.PellMinimumExact.exactNontrivial
