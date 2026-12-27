import PartitionTraceBase
import PartitionOneReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PartitionOne
open Peanlib.PartitionTraceBase Peanlib.ScopeListSum
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.PartitionTraceBase.CodedOne
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA closed coded type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PartitionOne.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no
theorem rawToCoded : RawOne→CodedOne := by
  intro raw deny
  exact deny appendTarget (rawOneToLaw raw)
theorem codedToRaw : CodedOne→RawOne := codedOneToRaw
theorem closedSemanticEquivalence : RawOne↔CodedOne := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PartitionOne
#print axioms Peanlib.PartitionOne.codedTarget
#print axioms Peanlib.PartitionOne.rawToCoded
#print axioms Peanlib.PartitionOne.codedToRaw
#print axioms Peanlib.PartitionOne.closedSemanticEquivalence
