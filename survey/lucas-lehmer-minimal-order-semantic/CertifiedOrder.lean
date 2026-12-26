import OrderSemantic
import LucasOrderFormal
import Lean.Util.CollectAxioms
namespace Peanlib.LLOrderSemantic
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo law) := env.find? `Peanlib.LucasOrderFormal.exportedNegative | throwError "missing unconditional PA export"
  let ty := mkConst `Peanlib.LLOrderSemantic.Coded
  let .ok true := Kernel.isDefEq env {} law.type ty | throwError "native full PA target differs from independently checked closed formula"
  addDecl (.thmDecl {name := `Peanlib.LLOrderSemantic.codedTarget,levelParams := [],type := ty,value := mkConst `Peanlib.LucasOrderFormal.exportedNegative})
#print axioms Peanlib.LLOrderSemantic.codedTarget
end Peanlib.LLOrderSemantic
