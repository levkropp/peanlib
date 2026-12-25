import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem smul_val {d:Int} (n x y:Int) : qmul (qint d n) ⟨x,y⟩=⟨n*x,n*y⟩ := by
  have h0 : (((n)*(x))+(((d)*(0:Int))*(y)))=((n)*(x)) := by
    have E : Eqv (rawAdd (rawMul (encode (n)) (encode (x))) (rawMul (rawMul (encode (d)) (natCode 0)) (encode (y)))) (rawMul (encode (n)) (encode (x))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode (n)).pos (encode (n)).neg (encode (x)).pos (encode (x)).neg (encode (d)).pos (encode (d)).neg (encode (y)).pos (encode (y)).neg))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (n)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (n)) (decode_encode (x))))
  have h1 : (((n)*(y))+((0:Int)*(x)))=((n)*(y)) := by
    have E : Eqv (rawAdd (rawMul (encode (n)) (encode (y))) (rawMul (natCode 0) (encode (x)))) (rawMul (encode (n)) (encode (y))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 (encode (n)).pos (encode (n)).neg (encode (y)).pos (encode (y)).neg (encode (x)).pos (encode (x)).neg)))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (n)) (decode_encode (y))) (mul_correct _ _ (natCode_correct 0) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (n)) (decode_encode (y))))
  change (⟨(((n)*(x))+(((d)*(0:Int))*(y))),(((n)*(y))+((0:Int)*(x)))⟩:Zsqrtd d)=⟨((n)*(x)),((n)*(y))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.smul_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.smul_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.smul_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.smul_val
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.smul_val: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.smul_val"
