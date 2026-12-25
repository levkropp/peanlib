import Replay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem y_mul {d:Int} (a b:Sol d) : py a b=sx a*sy b+sy a*sx b := by
  have h0 : (((sx a)*(sy b))+((sy a)*(sx b)))=(((sx a)*(sy b))+((sy a)*(sx b))) := by
    have E : Eqv (rawAdd (rawMul (encode (sx a)) (encode (sy b))) (rawMul (encode (sy a)) (encode (sx b)))) (rawAdd (rawMul (encode (sx a)) (encode (sy b))) (rawMul (encode (sy a)) (encode (sx b)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 (encode (sx a)).pos (encode (sx a)).neg (encode (sy b)).pos (encode (sy b)).neg (encode (sy a)).pos (encode (sy a)).neg (encode (sx b)).pos (encode (sx b)).neg)))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (sx a)) (decode_encode (sy b))) (mul_correct _ _ (decode_encode (sy a)) (decode_encode (sx b)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (sx a)) (decode_encode (sy b))) (mul_correct _ _ (decode_encode (sy a)) (decode_encode (sx b)))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.y_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.y_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.y_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.y_mul
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.y_mul: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.y_mul"
