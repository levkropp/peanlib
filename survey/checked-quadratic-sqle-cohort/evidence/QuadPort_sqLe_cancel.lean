import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_cancel {c d x y z w:Nat} (zw:qSqLe y d x c) (h:qSqLe (x+z) c (y+w) d) : qSqLe z c w d := by
  apply nleToLe
  intro no
  exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 c d x y z w (leToNLe zw) (leToNLe h) no))))
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_cancel
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_cancel
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_cancel"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_cancel
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_cancel: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_cancel"
