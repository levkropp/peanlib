import LucasLehmerSufficiencyFormal
import LLSuffHost
import Lean.Util.CollectAxioms
namespace Peanlib.LucasLehmerSufficiencyExact
open Peanlib.LLSuffHost Peanlib.ScopeListSum
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo law) := env.find? `Peanlib.LucasLehmerSufficiencyFormal.exportedNegative | throwError "missing unconditional PA export"
  let ty := mkConst `Peanlib.LLSuffHost.SuffLaw
  let .ok true := Kernel.isDefEq env {} law.type ty | throwError "native full PA target differs from independently checked closed formula"
  addDecl (.thmDecl {name := `Peanlib.LucasLehmerSufficiencyExact.certifiedLaw,levelParams := [],type := ty,value := mkConst `Peanlib.LucasLehmerSufficiencyFormal.exportedNegative})
theorem exact : ∀ p : Nat, 1<p → cleanLLTest p → CleanPrime (llQ p) :=
  sufficiencyConditional certifiedLaw
end Peanlib.LucasLehmerSufficiencyExact
#print axioms Peanlib.LucasLehmerSufficiencyExact.certifiedLaw
#print axioms Peanlib.LucasLehmerSufficiencyExact.exact
