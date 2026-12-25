import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_mul {d:Int} (z w:Zsqrtd d) : (qmul z w).re=z.re*w.re+d*z.im*w.im := by
  have h0 : (((z.re)*(w.re))+(((d)*(z.im))*(w.im)))=(((z.re)*(w.re))+(((d)*(z.im))*(w.im))) := by
    have E : Eqv (rawAdd (rawMul (encode (z.re)) (encode (w.re))) (rawMul (rawMul (encode (d)) (encode (z.im))) (encode (w.im)))) (rawAdd (rawMul (encode (z.re)) (encode (w.re))) (rawMul (rawMul (encode (d)) (encode (z.im))) (encode (w.im)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun f14 _ => no (f14 (encode (z.re)).pos (encode (z.re)).neg (encode (w.re)).pos (encode (w.re)).neg (encode (d)).pos (encode (d)).neg (encode (z.im)).pos (encode (z.im)).neg (encode (w.im)).pos (encode (w.im)).neg))))))))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (z.re)) (decode_encode (w.re))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (z.im))) (decode_encode (w.im)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (z.re)) (decode_encode (w.re))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (z.im))) (decode_encode (w.im)))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_mul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_mul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_mul"
