import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_def {d:Int} (n:Zsqrtd d) : qnorm n=n.re*n.re-d*n.im*n.im := by
  have h0 : (((n.re)*(n.re))-(((d)*(n.im))*(n.im)))=(((n.re)*(n.re))-(((d)*(n.im))*(n.im))) := by
    have E : Eqv (rawAdd (rawMul (encode (n.re)) (encode (n.re))) (rawNeg (rawMul (rawMul (encode (d)) (encode (n.im))) (encode (n.im))))) (rawAdd (rawMul (encode (n.re)) (encode (n.re))) (rawNeg (rawMul (rawMul (encode (d)) (encode (n.im))) (encode (n.im))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun f25 t25 => no (t25 (encode (n.re)).pos (encode (n.re)).neg (encode (d)).pos (encode (d)).neg (encode (n.im)).pos (encode (n.im)).neg)))))))))))))))))))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (n.re)) (decode_encode (n.re))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (n.im))) (decode_encode (n.im))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (n.re)) (decode_encode (n.re))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (n.im))) (decode_encode (n.im))))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_def
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_def
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_def"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_def
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_def: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_def"
