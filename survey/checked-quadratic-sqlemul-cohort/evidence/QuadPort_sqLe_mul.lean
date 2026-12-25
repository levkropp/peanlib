import Replay
import SqLeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuadSqLe
theorem sqLe_mul {d x y z w:Nat} :
    (qSqLe x 1 y d → qSqLe z 1 w d → qSqLe (x*w+y*z) d (x*z+d*y*w) 1) ∧
    (qSqLe x 1 y d → qSqLe w d z 1 → qSqLe (x*z+d*y*w) 1 (x*w+y*z) d) ∧
    (qSqLe y d x 1 → qSqLe z 1 w d → qSqLe (x*z+d*y*w) 1 (x*w+y*z) d) ∧
    (qSqLe y d x 1 → qSqLe w d z 1 → qSqLe (x*w+y*z) d (x*z+d*y*w) 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h k
    apply nleToLe
    intro no
    exact Replay.exportedNegative (fun f _ => f d x y z w (leToNLe h) (leToNLe k) no)
  · intro h k
    apply nleToLe
    intro no
    exact Replay.exportedNegative (fun _ t => t (fun f _ => f d x y z w (leToNLe h) (leToNLe k) no))
  · intro h k
    apply nleToLe
    intro no
    exact Replay.exportedNegative (fun _ t => t (fun _ u => u (fun f _ => f d x y z w (leToNLe h) (leToNLe k) no)))
  · intro h k
    apply nleToLe
    intro no
    exact Replay.exportedNegative (fun _ t => t (fun _ u => u (fun _ f => f d x y z w (leToNLe h) (leToNLe k) no)))
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.sqLe_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sqLe_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.sqLe_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sqLe_mul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.sqLe_mul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.sqLe_mul"
