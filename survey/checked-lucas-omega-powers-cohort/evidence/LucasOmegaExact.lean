import LucasOmegaFormal
import NativeGraphHost
import Lean.Util.CollectAxioms
namespace Peanlib.LucasOmegaExact
open Peanlib.LLOmegaHost Peanlib.ScopeListSum
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo law) := env.find? `Peanlib.LucasOmegaFormal.exportedNegative | throwError "missing unconditional PA export"
  let ty := mkConst `Peanlib.LLOmegaHost.OmegaBundle
  let .ok true := Kernel.isDefEq env {} law.type ty | throwError "native full PA target differs from independently checked closed formula"
  addDecl (.thmDecl {name := `Peanlib.LucasOmegaExact.certifiedLaw,levelParams := [],type := ty,value := mkConst `Peanlib.LucasOmegaFormal.exportedNegative})
theorem negative : ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = negOne (llMinQ (p+2)) :=
  negativeConditional certifiedLaw
theorem positive : ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → power (llMinQ (p+2)) (Nat.pow 2 (p+2)) = llXOne (llMinQ (p+2)) :=
  positiveConditional certifiedLaw
end Peanlib.LucasOmegaExact
#print axioms Peanlib.LucasOmegaExact.certifiedLaw
#print axioms Peanlib.LucasOmegaExact.negative
#print axioms Peanlib.LucasOmegaExact.positive
