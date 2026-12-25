import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_ofInt {d:Int} (n:Int) : (qint d n).im=0 := by
  have h0 : (0:Int)=(0:Int) := by
    have E : Eqv (natCode 0) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun f7 _ => no (f7)))))))))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_ofInt
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_ofInt
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_ofInt"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_ofInt
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_ofInt: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_ofInt"
