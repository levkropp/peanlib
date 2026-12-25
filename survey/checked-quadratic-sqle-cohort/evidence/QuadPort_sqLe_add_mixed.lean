import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_add_mixed {c d x y z w:Nat} (xy:qSqLe x c y d) (zw:qSqLe z c w d) : c*(x*z)≤d*(y*w) := by
  apply nleToLe
  intro no
  exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 c d x y z w (leToNLe xy) (leToNLe zw) no))
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_add_mixed
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_add_mixed
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_add_mixed"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_add_mixed
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_add_mixed: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_add_mixed"
