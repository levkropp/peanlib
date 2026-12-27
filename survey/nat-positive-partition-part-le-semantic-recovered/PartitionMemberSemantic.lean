import PartitionTraceBase
import PartitionMemberReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PartitionMember
open Peanlib.PartitionTraceBase Peanlib.ScopeListSum
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.PartitionTraceBase.CodedMember
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA closed coded type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PartitionMember.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no
theorem rawToCoded : RawMember→CodedMember := by
  intro raw deny
  exact deny appendTarget (rawMemberToLaw raw)
theorem codedToRaw : CodedMember→RawMember := codedMemberToRaw
theorem closedSemanticEquivalence : RawMember↔CodedMember := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PartitionMember
#print axioms Peanlib.PartitionMember.codedTarget
#print axioms Peanlib.PartitionMember.rawToCoded
#print axioms Peanlib.PartitionMember.codedToRaw
#print axioms Peanlib.PartitionMember.closedSemanticEquivalence
