import Replay
import PellPolynomialSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem x_sub_y_dvd_pow_lem (y2 y1 y0 yn1 yn0 xn1 xn0 ay a2:Int) : (a2*yn1-yn0)*ay+y2-(a2*xn1-xn0)=y2-a2*y1+y0+a2*(yn1*ay+y1-xn1)-(yn0*ay+y0-xn0) := by
  have h0 : ((((((a2)*(yn1))-(yn0))*(ay))+(y2))-(((a2)*(xn1))-(xn0)))=(((((y2)-((a2)*(y1)))+(y0))+((a2)*((((yn1)*(ay))+(y1))-(xn1))))-((((yn0)*(ay))+(y0))-(xn0))) := by
    have E : Eqv (rawAdd (rawAdd (rawMul (rawAdd (rawMul (encode (a2)) (encode (yn1))) (rawNeg (encode (yn0)))) (encode (ay))) (encode (y2))) (rawNeg (rawAdd (rawMul (encode (a2)) (encode (xn1))) (rawNeg (encode (xn0)))))) (rawAdd (rawAdd (rawAdd (rawAdd (encode (y2)) (rawNeg (rawMul (encode (a2)) (encode (y1))))) (encode (y0))) (rawMul (encode (a2)) (rawAdd (rawAdd (rawMul (encode (yn1)) (encode (ay))) (encode (y1))) (rawNeg (encode (xn1)))))) (rawNeg (rawAdd (rawAdd (rawMul (encode (yn0)) (encode (ay))) (encode (y0))) (rawNeg (encode (xn0)))))) := by
      unfold Eqv
      exact Replay.exportedNegative (encode (a2)).pos (encode (a2)).neg (encode (yn1)).pos (encode (yn1)).neg (encode (yn0)).pos (encode (yn0)).neg (encode (ay)).pos (encode (ay)).neg (encode (y2)).pos (encode (y2)).neg (encode (xn1)).pos (encode (xn1)).neg (encode (xn0)).pos (encode (xn0)).neg (encode (y1)).pos (encode (y1)).neg (encode (y0)).pos (encode (y0)).neg
    exact (add_correct _ _ (add_correct _ _ (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (a2)) (decode_encode (yn1))) (neg_correct _ (decode_encode (yn0)))) (decode_encode (ay))) (decode_encode (y2))) (neg_correct _ (add_correct _ _ (mul_correct _ _ (decode_encode (a2)) (decode_encode (xn1))) (neg_correct _ (decode_encode (xn0)))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (add_correct _ _ (add_correct _ _ (add_correct _ _ (decode_encode (y2)) (neg_correct _ (mul_correct _ _ (decode_encode (a2)) (decode_encode (y1))))) (decode_encode (y0))) (mul_correct _ _ (decode_encode (a2)) (add_correct _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (yn1)) (decode_encode (ay))) (decode_encode (y1))) (neg_correct _ (decode_encode (xn1)))))) (neg_correct _ (add_correct _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (yn0)) (decode_encode (ay))) (decode_encode (y0))) (neg_correct _ (decode_encode (xn0)))))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.x_sub_y_dvd_pow_lem
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_sub_y_dvd_pow_lem
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.x_sub_y_dvd_pow_lem"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_sub_y_dvd_pow_lem
 unless ax.isEmpty do throwError "Axioms in Pell.x_sub_y_dvd_pow_lem: {ax}"
 logInfo "exact zero-axiom: Pell.x_sub_y_dvd_pow_lem"
