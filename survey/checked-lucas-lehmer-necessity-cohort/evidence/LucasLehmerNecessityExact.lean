import LucasLehmerNecessityFormal
import LLNecessityHost
import Lean.Util.CollectAxioms
namespace Peanlib.LucasLehmerNecessityExact
open Peanlib.LLNecessityHost Peanlib.LLSuffHost Peanlib.ScopeListSum
open Lean Elab Command
set_option maxHeartbeats 768000000
set_option maxRecDepth 65536
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo law) := env.find? `Peanlib.LucasLehmerNecessityFormal.exportedNegative | throwError "missing unconditional PA export"
  let ty := mkConst `Peanlib.LLNecessityHost.NecessityLaw
  let .ok true := Kernel.isDefEq env {} law.type ty | throwError "native full PA target differs from independently checked closed formula"
  addDecl (.thmDecl {name := `Peanlib.LucasLehmerNecessityExact.certifiedLaw,levelParams := [],type := ty,value := mkConst `Peanlib.LucasLehmerNecessityFormal.exportedNegative})
theorem exact : ∀ p : Nat, 3≤p → CleanPrime (llQ p) → cleanLLTest p :=
  necessityConditional certifiedLaw
end Peanlib.LucasLehmerNecessityExact
#print axioms Peanlib.LucasLehmerNecessityExact.certifiedLaw
#print axioms Peanlib.LucasLehmerNecessityExact.exact
