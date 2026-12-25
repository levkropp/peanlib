import SharedFreshStandalone
import OldCarryReceipt
open Lean
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace ExactCarry
run_cmd do
  let entries : List (Name × Expr × Name) := [
    (``Replay.paProof,.const ``PAFresh.paProof [],`ExactCarry.paProof),
    (``Replay.paSound,.const ``PAFresh.paSound [],`ExactCarry.paSound),
    (``Replay.exportedNegative,mkApp (.const ``PAFresh.exportedNegative []) (.const ``Peanis.emptyEnv []),`ExactCarry.exportedNegative),
    (``Replay.exported,.const ``PAFresh.exported [],`ExactCarry.exported)]
  for (old,value,newName) in entries do
    let env ← getEnv
    let some oldInfo := env.find? old | throwError "old theorem missing {old}"
    let .ok inferred := Kernel.check env {} value | throwError "stock check failed {newName}"
    let .ok true := Kernel.isDefEq env {} inferred oldInfo.type | throwError "stock exact type mismatch {old}"
    Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=newName,levelParams:=[],type:=oldInfo.type,value:=value})
    logInfo m!"stock Kernel.check + isDefEq + new theorem exact old type: {old}"
#print axioms ExactCarry.paProof
#print axioms ExactCarry.paSound
#print axioms ExactCarry.exportedNegative
#print axioms ExactCarry.exported
end ExactCarry