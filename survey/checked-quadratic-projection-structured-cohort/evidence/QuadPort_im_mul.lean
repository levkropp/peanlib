import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_mul {d:Int} (z w:Zsqrtd d) : (qmul z w).im=z.re*w.im+z.im*w.re := by
  have h0 : (((z.re)*(w.im))+((z.im)*(w.re)))=(((z.re)*(w.im))+((z.im)*(w.re))) := by
    have E : Eqv (rawAdd (rawMul (encode (z.re)) (encode (w.im))) (rawMul (encode (z.im)) (encode (w.re)))) (rawAdd (rawMul (encode (z.re)) (encode (w.im))) (rawMul (encode (z.im)) (encode (w.re)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun f15 _ => no (f15 (encode (z.re)).pos (encode (z.re)).neg (encode (w.im)).pos (encode (w.im)).neg (encode (z.im)).pos (encode (z.im)).neg (encode (w.re)).pos (encode (w.re)).neg)))))))))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (z.re)) (decode_encode (w.im))) (mul_correct _ _ (decode_encode (z.im)) (decode_encode (w.re)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (z.re)) (decode_encode (w.im))) (mul_correct _ _ (decode_encode (z.im)) (decode_encode (w.re)))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_mul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_mul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_mul"
