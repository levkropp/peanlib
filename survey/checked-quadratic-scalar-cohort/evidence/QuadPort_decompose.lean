import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem decompose {d x y:Int} : (⟨x,y⟩:Zsqrtd d)=qadd (qint d x) (qmul (qsqrtd d) (qint d y)) := by
  have h0 : (x)=((x)+(((0:Int)*(y))+(((d)*(1:Int))*(0:Int)))) := by
    have E : Eqv (encode (x)) (rawAdd (encode (x)) (rawAdd (rawMul (natCode 0) (encode (y))) (rawMul (rawMul (encode (d)) (natCode 1)) (natCode 0)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun f10 _ => no (f10 (encode (x)).pos (encode (x)).neg (encode (y)).pos (encode (y)).neg (encode (d)).pos (encode (d)).neg))))))))))))
    exact (decode_encode (x)).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (decode_encode (x)) (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (decode_encode (y))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 1)) (natCode_correct 0)))))
  have h1 : (y)=((0:Int)+(((0:Int)*(0:Int))+((1:Int)*(y)))) := by
    have E : Eqv (encode (y)) (rawAdd (natCode 0) (rawAdd (rawMul (natCode 0) (natCode 0)) (rawMul (natCode 1) (encode (y))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun f11 _ => no (f11 (encode (y)).pos (encode (y)).neg)))))))))))))
    exact (decode_encode (y)).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (natCode_correct 0) (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (natCode_correct 0)) (mul_correct _ _ (natCode_correct 1) (decode_encode (y))))))
  change (⟨(x),(y)⟩:Zsqrtd d)=⟨((x)+(((0:Int)*(y))+(((d)*(1:Int))*(0:Int)))),((0:Int)+(((0:Int)*(0:Int))+((1:Int)*(y))))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.decompose
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.decompose
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.decompose"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.decompose
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.decompose: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.decompose"
