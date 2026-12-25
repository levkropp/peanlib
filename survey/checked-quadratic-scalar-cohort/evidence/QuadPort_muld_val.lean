import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem muld_val {d:Int} (x y:Int) : qmul (qsqrtd d) ⟨x,y⟩=⟨d*y,x⟩ := by
  have h0 : (((0:Int)*(x))+(((d)*(1:Int))*(y)))=((d)*(y)) := by
    have E : Eqv (rawAdd (rawMul (natCode 0) (encode (x))) (rawMul (rawMul (encode (d)) (natCode 1)) (encode (y)))) (rawMul (encode (d)) (encode (y))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => no (f4 (encode (x)).pos (encode (x)).neg (encode (d)).pos (encode (d)).neg (encode (y)).pos (encode (y)).neg))))))
    exact (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 1)) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (d)) (decode_encode (y))))
  have h1 : (((0:Int)*(y))+((1:Int)*(x)))=(x) := by
    have E : Eqv (rawAdd (rawMul (natCode 0) (encode (y))) (rawMul (natCode 1) (encode (x)))) (encode (x)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5 (encode (y)).pos (encode (y)).neg (encode (x)).pos (encode (x)).neg)))))))
    exact (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (decode_encode (y))) (mul_correct _ _ (natCode_correct 1) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (x)))
  change (⟨(((0:Int)*(x))+(((d)*(1:Int))*(y))),(((0:Int)*(y))+((1:Int)*(x)))⟩:Zsqrtd d)=⟨((d)*(y)),(x)⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.muld_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.muld_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.muld_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.muld_val
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.muld_val: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.muld_val"
