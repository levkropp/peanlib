import SharedLargeWitness
import Replay
open Peanis Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace PALarge
theorem sourceExact : Derives .pa [] Replay.target := directProof
theorem paProof : Replay.target.scoped 0 0 ∧ Replay.target.firstOrder ∧ Derives .pa [] Replay.target :=
  ⟨rfl,rfl,sourceExact⟩
theorem paSound (ρ : Env) : Holds ρ Replay.target := sound sourceExact ρ (fun _ mem => nomatch mem)
theorem semanticNegative : (negative Replay.target).denote emptyEnv :=
  (negative_iff Replay.target emptyEnv).mp (paSound emptyEnv)
theorem semanticExported (em : ∀ P : Prop, P ∨ ¬P) : (translate Replay.target).denote emptyEnv :=
  (translation_iff em Replay.target emptyEnv).mp (paSound emptyEnv)
run_cmd do
  let entries : List (Name × Expr × Name) := [
    (``Replay.exportedNegative,.const ``PALarge.semanticNegative [],`PALarge.exportedNegative),
    (``Replay.exported,.const ``PALarge.semanticExported [],`PALarge.exported)]
  for (old,value,newName) in entries do
    let env ← getEnv
    let some oldInfo := env.find? old | throwError "missing old theorem"
    let .ok ty := Kernel.check env {} value | throwError "check failed"
    let .ok true := Kernel.isDefEq env {} ty oldInfo.type | throwError "type mismatch"
    Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=newName,levelParams:=[],type:=oldInfo.type,value:=value})
    logInfo m!"exact stock old output type {old}"
#print axioms sourceExact
#print axioms paProof
#print axioms paSound
#print axioms exportedNegative
#print axioms exported
end PALarge