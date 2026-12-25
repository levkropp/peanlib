import SharedEmitter
import AuthorizedCarryTarget
open Lean Peanis PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace AuthorizedPAFresh
run_cmd do
  let .some p := AuthorizedCarryTarget.expectedTarget | throwError "missing authorized target"
  unless p == AuthorizedCarryTarget.authorizedFormula do throwError "target mismatch"
  let act : SharedDirect.M Expr := do
    let pe ← SharedDirect.formM p
    let ctx ← SharedDirect.nilM
    return DirectPA.deriveType ctx.expr pe
  let .some (value,_) := act.run {} | throwError "target emit failed"
  Lean.Elab.Command.liftCoreM <| addDecl (.defnDecl {
    name := `AuthorizedPAFresh.statement,levelParams:=[],type:=.sort .zero,value:=value,
    hints:=.abbrev,safety:=.safe })
theorem exact_statement : statement = Derives .pa [] AuthorizedCarryTarget.authorizedFormula := rfl
#print axioms statement
#print axioms exact_statement
end AuthorizedPAFresh

