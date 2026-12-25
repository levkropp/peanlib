import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_smul {d:Int} (a:Int) (b:Zsqrtd d) : (qmul (qint d a) b).re=a*b.re := by
  have h0 : (((a)*(b.re))+(((d)*(0:Int))*(b.im)))=((a)*(b.re)) := by
    have E : Eqv (rawAdd (rawMul (encode (a)) (encode (b.re))) (rawMul (rawMul (encode (d)) (natCode 0)) (encode (b.im)))) (rawMul (encode (a)) (encode (b.re))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun f12 _ => no (f12 (encode (a)).pos (encode (a)).neg (encode (b.re)).pos (encode (b.re)).neg (encode (d)).pos (encode (d)).neg (encode (b.im)).pos (encode (b.im)).neg))))))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (a)) (decode_encode (b.re))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (decode_encode (b.im)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (a)) (decode_encode (b.re))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_smul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_smul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_smul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_smul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_smul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_smul"
