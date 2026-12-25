import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem smuld_val {d:Int} (n x y:Int) : qmul (qmul (qsqrtd d) (qint d n)) ⟨x,y⟩=⟨d*n*y,n*x⟩ := by
  have h0 : (((((0:Int)*(n))+(((d)*(1:Int))*(0:Int)))*(x))+(((d)*(((0:Int)*(0:Int))+((1:Int)*(n))))*(y)))=(((d)*(n))*(y)) := by
    have E : Eqv (rawAdd (rawMul (rawAdd (rawMul (natCode 0) (encode (n))) (rawMul (rawMul (encode (d)) (natCode 1)) (natCode 0))) (encode (x))) (rawMul (rawMul (encode (d)) (rawAdd (rawMul (natCode 0) (natCode 0)) (rawMul (natCode 1) (encode (n))))) (encode (y)))) (rawMul (rawMul (encode (d)) (encode (n))) (encode (y))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun f8 _ => no (f8 (encode (n)).pos (encode (n)).neg (encode (d)).pos (encode (d)).neg (encode (x)).pos (encode (x)).neg (encode (y)).pos (encode (y)).neg))))))))))
    exact (add_correct _ _ (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (decode_encode (n))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 1)) (natCode_correct 0))) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (natCode_correct 0)) (mul_correct _ _ (natCode_correct 1) (decode_encode (n))))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (n))) (decode_encode (y))))
  have h1 : (((((0:Int)*(n))+(((d)*(1:Int))*(0:Int)))*(y))+((((0:Int)*(0:Int))+((1:Int)*(n)))*(x)))=((n)*(x)) := by
    have E : Eqv (rawAdd (rawMul (rawAdd (rawMul (natCode 0) (encode (n))) (rawMul (rawMul (encode (d)) (natCode 1)) (natCode 0))) (encode (y))) (rawMul (rawAdd (rawMul (natCode 0) (natCode 0)) (rawMul (natCode 1) (encode (n)))) (encode (x)))) (rawMul (encode (n)) (encode (x))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun f9 _ => no (f9 (encode (n)).pos (encode (n)).neg (encode (d)).pos (encode (d)).neg (encode (y)).pos (encode (y)).neg (encode (x)).pos (encode (x)).neg)))))))))))
    exact (add_correct _ _ (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (decode_encode (n))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 1)) (natCode_correct 0))) (decode_encode (y))) (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (natCode_correct 0)) (mul_correct _ _ (natCode_correct 1) (decode_encode (n)))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (n)) (decode_encode (x))))
  change (⟨(((((0:Int)*(n))+(((d)*(1:Int))*(0:Int)))*(x))+(((d)*(((0:Int)*(0:Int))+((1:Int)*(n))))*(y))),(((((0:Int)*(n))+(((d)*(1:Int))*(0:Int)))*(y))+((((0:Int)*(0:Int))+((1:Int)*(n)))*(x)))⟩:Zsqrtd d)=⟨(((d)*(n))*(y)),((n)*(x))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.smuld_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.smuld_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.smuld_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.smuld_val
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.smuld_val: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.smuld_val"
