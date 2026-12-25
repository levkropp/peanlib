import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_add {d:Int} (z w:Zsqrtd d) : (qadd z w).im=z.im+w.im := by
  have h0 : ((z.im)+(w.im))=((z.im)+(w.im)) := by
    have E : Eqv (rawAdd (encode (z.im)) (encode (w.im))) (rawAdd (encode (z.im)) (encode (w.im))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun f13 _ => no (f13 (encode (z.im)).pos (encode (z.im)).neg (encode (w.im)).pos (encode (w.im)).neg)))))))))))))))
    exact (add_correct _ _ (decode_encode (z.im)) (decode_encode (w.im))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (decode_encode (z.im)) (decode_encode (w.im))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_add
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_add: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_add"
