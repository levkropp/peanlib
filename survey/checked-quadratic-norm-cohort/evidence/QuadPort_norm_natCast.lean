import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem norm_natCast {d:Int} (n:Nat) : qnorm (qnat d n)=Int.ofNat n*Int.ofNat n := by
  have h0 : (((Int.ofNat n)*(Int.ofNat n))-(((d)*(0:Int))*(0:Int)))=((Int.ofNat n)*(Int.ofNat n)) := by
    have E : Eqv (rawAdd (rawMul (encode (Int.ofNat n)) (encode (Int.ofNat n))) (rawNeg (rawMul (rawMul (encode (d)) (natCode 0)) (natCode 0)))) (rawMul (encode (Int.ofNat n)) (encode (Int.ofNat n))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun f7 _ => no (f7 (encode (Int.ofNat n)).pos (encode (Int.ofNat n)).neg (encode (d)).pos (encode (d)).neg)))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (Int.ofNat n))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (natCode_correct 0)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (Int.ofNat n))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_natCast
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_natCast
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_natCast"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_natCast
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_natCast: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_natCast"
