import PartitionTraceBase
import PartitionZeroReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PartitionZero
open Peanlib.PartitionTraceBase Peanlib.ScopeListSum
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.PartitionTraceBase.CodedZero
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA closed coded type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PartitionZero.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no
theorem rawToCoded : RawZero→CodedZero := by
  intro raw deny
  exact deny appendTarget (rawZeroToLaw raw)
theorem codedToRaw : CodedZero→RawZero := codedZeroToRaw
theorem closedSemanticEquivalence : RawZero↔CodedZero := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PartitionZero
#print axioms Peanlib.PartitionZero.codedTarget
#print axioms Peanlib.PartitionZero.rawToCoded
#print axioms Peanlib.PartitionZero.codedToRaw
#print axioms Peanlib.PartitionZero.closedSemanticEquivalence
