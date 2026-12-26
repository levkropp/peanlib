import PellMatiyasevicSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedPellMatiyasevic
abbrev SavedType := ∀ {a k x y:Nat}, MatLHS a k x y ↔ MatRHS a k x y
end Peanlib.CheckedPellMatiyasevic
open Lean Meta Elab Command
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.matiyasevic
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type (mkConst ``Peanlib.CheckedPellMatiyasevic.SavedType) | throwError "full source shape mismatch"
 logInfo "full actual original theorem type definitionally equal"
