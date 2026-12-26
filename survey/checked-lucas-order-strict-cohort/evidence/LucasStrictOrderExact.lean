import LucasStrictOrderFormal
import LLStrictOrderHost
import Lean.Util.CollectAxioms
namespace Peanlib.LucasStrictOrderExact
open Peanlib.LLStrictOrderHost Peanlib.ScopeListSum
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo law) := env.find? `Peanlib.LucasStrictOrderFormal.exportedNegative | throwError "missing unconditional PA export"
  let ty := mkConst `Peanlib.LLStrictOrderHost.StrictLaw
  let .ok true := Kernel.isDefEq env {} law.type ty | throwError "native full PA target differs from independently checked closed formula"
  addDecl (.thmDecl {name := `Peanlib.LucasStrictOrderExact.certifiedLaw,levelParams := [],type := ty,value := mkConst `Peanlib.LucasStrictOrderFormal.exportedNegative})
theorem exact : ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → Nat.pow 2 (p+2) < Nat.pow (llMinQ (p+2)) 2 :=
  strictConditional certifiedLaw
end Peanlib.LucasStrictOrderExact
#print axioms Peanlib.LucasStrictOrderExact.certifiedLaw
#print axioms Peanlib.LucasStrictOrderExact.exact
