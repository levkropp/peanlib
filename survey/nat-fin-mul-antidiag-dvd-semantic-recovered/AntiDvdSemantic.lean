import AntiBase
import AntiDvdReplay
import Lean.Util.CollectAxioms
namespace Peanlib.AntiD
open Peanlib.AntiBase Peanlib.ScopeListSum
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.AntiBase.CodedD
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA closed coded type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.AntiD.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no
theorem rawToCoded : RawD→CodedD := by
  intro raw deny
  exact deny appendTarget (rawDToLaw raw)
theorem codedToRaw : CodedD→RawD := codedDToRaw
theorem closedSemanticEquivalence : RawD↔CodedD := ⟨rawToCoded,codedToRaw⟩
end Peanlib.AntiD
#print axioms Peanlib.AntiD.codedTarget
#print axioms Peanlib.AntiD.rawToCoded
#print axioms Peanlib.AntiD.codedToRaw
#print axioms Peanlib.AntiD.closedSemanticEquivalence
