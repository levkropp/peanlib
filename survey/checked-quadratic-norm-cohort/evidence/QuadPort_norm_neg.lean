import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_neg {d:Int} (x:Zsqrtd d) : qnorm (qneg x)=qnorm x := by
  have h0 : (((-(x.re))*(-(x.re)))-(((d)*(-(x.im)))*(-(x.im))))=(((x.re)*(x.re))-(((d)*(x.im))*(x.im))) := by
    have E : Eqv (rawAdd (rawMul (rawNeg (encode (x.re))) (rawNeg (encode (x.re)))) (rawNeg (rawMul (rawMul (encode (d)) (rawNeg (encode (x.im)))) (rawNeg (encode (x.im)))))) (rawAdd (rawMul (encode (x.re)) (encode (x.re))) (rawNeg (rawMul (rawMul (encode (d)) (encode (x.im))) (encode (x.im))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode (x.re)).pos (encode (x.re)).neg (encode (d)).pos (encode (d)).neg (encode (x.im)).pos (encode (x.im)).neg))))
    exact (add_correct _ _ (mul_correct _ _ (neg_correct _ (decode_encode (x.re))) (neg_correct _ (decode_encode (x.re)))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (x.im)))) (neg_correct _ (decode_encode (x.im)))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x.re)) (decode_encode (x.re))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (x.im))) (decode_encode (x.im))))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_neg
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_neg
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_neg"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_neg
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_neg: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_neg"
