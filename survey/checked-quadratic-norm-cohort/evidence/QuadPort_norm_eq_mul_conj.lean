import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_eq_mul_conj {d:Int} (n:Zsqrtd d) : qint d (qnorm n)=qmul n (qstar n) := by
  have h0 : (((n.re)*(n.re))-(((d)*(n.im))*(n.im)))=(((n.re)*(n.re))+(((d)*(n.im))*(-(n.im)))) := by
    have E : Eqv (rawAdd (rawMul (encode (n.re)) (encode (n.re))) (rawNeg (rawMul (rawMul (encode (d)) (encode (n.im))) (encode (n.im))))) (rawAdd (rawMul (encode (n.re)) (encode (n.re))) (rawMul (rawMul (encode (d)) (encode (n.im))) (rawNeg (encode (n.im))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f0 _ => no (f0 (encode (n.re)).pos (encode (n.re)).neg (encode (d)).pos (encode (d)).neg (encode (n.im)).pos (encode (n.im)).neg))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (n.re)) (decode_encode (n.re))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (n.im))) (decode_encode (n.im))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (n.re)) (decode_encode (n.re))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (n.im))) (neg_correct _ (decode_encode (n.im))))))
  have h1 : (0:Int)=(((n.re)*(-(n.im)))+((n.im)*(n.re))) := by
    have E : Eqv (natCode 0) (rawAdd (rawMul (encode (n.re)) (rawNeg (encode (n.im)))) (rawMul (encode (n.im)) (encode (n.re)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode (n.re)).pos (encode (n.re)).neg (encode (n.im)).pos (encode (n.im)).neg)))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (n.re)) (neg_correct _ (decode_encode (n.im)))) (mul_correct _ _ (decode_encode (n.im)) (decode_encode (n.re)))))
  change (⟨(((n.re)*(n.re))-(((d)*(n.im))*(n.im))),(0:Int)⟩:Zsqrtd d)=⟨(((n.re)*(n.re))+(((d)*(n.im))*(-(n.im)))),(((n.re)*(-(n.im)))+((n.im)*(n.re)))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_eq_mul_conj
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_eq_mul_conj
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_eq_mul_conj"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_eq_mul_conj
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_eq_mul_conj: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_eq_mul_conj"
