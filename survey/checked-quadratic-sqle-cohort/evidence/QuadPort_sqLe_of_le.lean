import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_of_le {c d x y z w:Nat} (xz:z≤x) (yw:y≤w) (xy:qSqLe x c y d) : qSqLe z c w d := by
  apply nleToLe
  intro no
  exact Replay.exportedNegative (fun f0 _ => f0 c d x y z w (leToNLe xz) (leToNLe yw) (leToNLe xy) no)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_of_le
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_of_le
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_of_le"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_of_le
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_of_le: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_of_le"
