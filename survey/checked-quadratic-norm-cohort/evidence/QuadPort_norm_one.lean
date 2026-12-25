import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_one {d:Int} : qnorm (qone d)=1 := by
  have h0 : (((1:Int)*(1:Int))-(((d)*(0:Int))*(0:Int)))=(1:Int) := by
    have E : Eqv (rawAdd (rawMul (natCode 1) (natCode 1)) (rawNeg (rawMul (rawMul (encode (d)) (natCode 0)) (natCode 0)))) (natCode 1) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5 (encode (d)).pos (encode (d)).neg)))))))
    exact (add_correct _ _ (mul_correct _ _ (natCode_correct 1) (natCode_correct 1)) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (natCode_correct 0)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 1))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_one
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_one: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_one"
