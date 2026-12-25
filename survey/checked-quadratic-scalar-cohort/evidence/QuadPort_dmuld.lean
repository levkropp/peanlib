import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem dmuld {d:Int} : qmul (qsqrtd d) (qsqrtd d)=qint d d := by
  have h0 : (((0:Int)*(0:Int))+(((d)*(1:Int))*(1:Int)))=(d) := by
    have E : Eqv (rawAdd (rawMul (natCode 0) (natCode 0)) (rawMul (rawMul (encode (d)) (natCode 1)) (natCode 1))) (encode (d)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun f6 _ => no (f6 (encode (d)).pos (encode (d)).neg))))))))
    exact (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (natCode_correct 0)) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 1)) (natCode_correct 1))).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (d)))
  have h1 : (((0:Int)*(1:Int))+((1:Int)*(0:Int)))=(0:Int) := by
    have E : Eqv (rawAdd (rawMul (natCode 0) (natCode 1)) (rawMul (natCode 1) (natCode 0))) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun f7 _ => no (f7)))))))))
    exact (add_correct _ _ (mul_correct _ _ (natCode_correct 0) (natCode_correct 1)) (mul_correct _ _ (natCode_correct 1) (natCode_correct 0))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  change (⟨(((0:Int)*(0:Int))+(((d)*(1:Int))*(1:Int))),(((0:Int)*(1:Int))+((1:Int)*(0:Int)))⟩:Zsqrtd d)=⟨(d),(0:Int)⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.dmuld
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.dmuld
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.dmuld"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.dmuld
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.dmuld: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.dmuld"
