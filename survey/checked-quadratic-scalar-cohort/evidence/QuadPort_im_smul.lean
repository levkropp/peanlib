import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_smul {d:Int} (a:Int) (b:Zsqrtd d) : (qmul (qint d a) b).im=a*b.im := by
  have h0 : (((a)*(b.im))+((0:Int)*(b.re)))=((a)*(b.im)) := by
    have E : Eqv (rawAdd (rawMul (encode (a)) (encode (b.im))) (rawMul (natCode 0) (encode (b.re)))) (rawMul (encode (a)) (encode (b.im))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun f13 _ => no (f13 (encode (a)).pos (encode (a)).neg (encode (b.im)).pos (encode (b.im)).neg (encode (b.re)).pos (encode (b.re)).neg)))))))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (a)) (decode_encode (b.im))) (mul_correct _ _ (natCode_correct 0) (decode_encode (b.re)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (a)) (decode_encode (b.im))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_smul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_smul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_smul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_smul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_smul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_smul"
