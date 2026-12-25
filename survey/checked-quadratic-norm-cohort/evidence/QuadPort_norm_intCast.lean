import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_intCast {d:Int} (n:Int) : qnorm (qint d n)=n*n := by
  have h0 : (((n)*(n))-(((d)*(0:Int))*(0:Int)))=((n)*(n)) := by
    have E : Eqv (rawAdd (rawMul (encode (n)) (encode (n))) (rawNeg (rawMul (rawMul (encode (d)) (natCode 0)) (natCode 0)))) (rawMul (encode (n)) (encode (n))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun f6 _ => no (f6 (encode (n)).pos (encode (n)).neg (encode (d)).pos (encode (d)).neg))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (n)) (decode_encode (n))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (natCode_correct 0)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (n)) (decode_encode (n))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_intCast
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_intCast
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_intCast"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_intCast
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_intCast: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_intCast"
