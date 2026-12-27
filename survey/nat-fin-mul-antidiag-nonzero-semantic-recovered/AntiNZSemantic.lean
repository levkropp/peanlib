import AntiBase
import AntiNZReplay
import Lean.Util.CollectAxioms
namespace Peanlib.AntiNZ
open Peanlib.AntiBase Peanlib.ScopeListSum
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.AntiBase.CodedNZ
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA closed coded type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.AntiNZ.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no
theorem rawToCoded : RawNZ→CodedNZ := by
  intro raw deny
  exact deny appendTarget (rawNZToLaw raw)
theorem codedToRaw : CodedNZ→RawNZ := codedNZToRaw
theorem closedSemanticEquivalence : RawNZ↔CodedNZ := ⟨rawToCoded,codedToRaw⟩
end Peanlib.AntiNZ
#print axioms Peanlib.AntiNZ.codedTarget
#print axioms Peanlib.AntiNZ.rawToCoded
#print axioms Peanlib.AntiNZ.codedToRaw
#print axioms Peanlib.AntiNZ.closedSemanticEquivalence
