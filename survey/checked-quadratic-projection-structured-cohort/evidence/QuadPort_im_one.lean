import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_one {d:Int} : (qone d).im = 0 := by
  have h0 : (0:Int)=(0:Int) := by
    have E : Eqv (natCode 0) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3)))))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_one
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_one: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_one"
