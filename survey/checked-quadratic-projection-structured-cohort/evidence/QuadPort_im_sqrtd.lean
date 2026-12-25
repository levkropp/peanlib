import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_sqrtd {d:Int} : (qsqrtd d).im = 1 := by
  have h0 : (1:Int)=(1:Int) := by
    have E : Eqv (natCode 1) (natCode 1) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5)))))))
    exact (natCode_correct 1).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 1))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_sqrtd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_sqrtd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_sqrtd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_sqrtd
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_sqrtd: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_sqrtd"
