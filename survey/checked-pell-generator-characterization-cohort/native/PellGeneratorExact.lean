import PellGeneratorSupport
import PellGeneratorFormal
import Lean.Util.CollectAxioms
namespace Peanlib.PellGeneratorExact
open Peanlib.PellGenerator Peanlib.CheckedPell Peanlib.PellFundNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : Peanlib.PellGenerator.Cert := Peanlib.PellGeneratorFormal.exportedNegative
theorem exactIff : ∀ {d:Int}, ∀ a:Sol d, Generator a ↔ Fund a := @genIff checked
theorem exactUnique : ∀ {d:Int}, Int.lt 0 d → ¬Peanlib.PellNonsquare.CleanSquare d →
    ∃! a:Sol d,Generator a := @Peanlib.PellGenerator.existsUnique checked
end Peanlib.PellGeneratorExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.pos_generator_iff_fundamental,`Peanlib.PellGeneratorExact.exactIff),(`Pell.existsUnique_pos_generator,`Peanlib.PellGeneratorExact.exactUnique)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch: {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellGeneratorExact.checked
#print axioms Peanlib.PellGeneratorExact.exactIff
#print axioms Peanlib.PellGeneratorExact.exactUnique
