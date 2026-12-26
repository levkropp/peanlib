import PellMulPriorReplay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem x_mul {d:Int} (a b:Sol d) : px a b=sx a*sx b+d*(sy a*sy b) := by
  have h0 : (((sx a)*(sx b))+(((d)*(sy a))*(sy b)))=(((sx a)*(sx b))+((d)*((sy a)*(sy b)))) := by
    have E : Eqv (rawAdd (rawMul (encode (sx a)) (encode (sx b))) (rawMul (rawMul (encode (d)) (encode (sy a))) (encode (sy b)))) (rawAdd (rawMul (encode (sx a)) (encode (sx b))) (rawMul (encode (d)) (rawMul (encode (sy a)) (encode (sy b))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellMulPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode (sx a)).pos (encode (sx a)).neg (encode (sx b)).pos (encode (sx b)).neg (encode (d)).pos (encode (d)).neg (encode (sy a)).pos (encode (sy a)).neg (encode (sy b)).pos (encode (sy b)).neg))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (sx a)) (decode_encode (sx b))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (sy a))) (decode_encode (sy b)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (sx a)) (decode_encode (sx b))) (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (sy a)) (decode_encode (sy b))))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.x_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.x_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_mul
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.x_mul: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.x_mul"
