import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_add {c d x y z w:Nat} (xy:qSqLe x c y d) (zw:qSqLe z c w d) : qSqLe (x+z) c (y+w) d := by
  apply nleToLe
  intro no
  exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 c d x y z w (leToNLe xy) (leToNLe zw) no)))
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_add
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_add: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_add"
