import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_smul {c d x y:Nat} (n:Nat) (xy:qSqLe x c y d) : qSqLe (n*x) c (n*y) d := by
  apply nleToLe
  intro no
  exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 c d x y n (leToNLe xy) no))))
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_smul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_smul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_smul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_smul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_smul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_smul"
