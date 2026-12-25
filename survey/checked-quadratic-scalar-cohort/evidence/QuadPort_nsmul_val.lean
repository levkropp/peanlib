import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem nsmul_val {d:Int} (n:Nat) (x y:Int) : qmul (qnat d n) ⟨x,y⟩=⟨Int.ofNat n*x,Int.ofNat n*y⟩ := by
  have h0 : (((Int.ofNat n)*(x))+(((d)*(0:Int))*(y)))=((Int.ofNat n)*(x)) := by
    have E : Eqv (rawAdd (rawMul (encode (Int.ofNat n)) (encode (x))) (rawMul (rawMul (encode (d)) (natCode 0)) (encode (y)))) (rawMul (encode (Int.ofNat n)) (encode (x))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f0 _ => no (f0 (encode (Int.ofNat n)).pos (encode (Int.ofNat n)).neg (encode (x)).pos (encode (x)).neg (encode (d)).pos (encode (d)).neg (encode (y)).pos (encode (y)).neg))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (natCode_correct 0)) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (x))))
  have h1 : (((Int.ofNat n)*(y))+((0:Int)*(x)))=((Int.ofNat n)*(y)) := by
    have E : Eqv (rawAdd (rawMul (encode (Int.ofNat n)) (encode (y))) (rawMul (natCode 0) (encode (x)))) (rawMul (encode (Int.ofNat n)) (encode (y))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode (Int.ofNat n)).pos (encode (Int.ofNat n)).neg (encode (y)).pos (encode (y)).neg (encode (x)).pos (encode (x)).neg)))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (y))) (mul_correct _ _ (natCode_correct 0) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (decode_encode (Int.ofNat n)) (decode_encode (y))))
  change (⟨(((Int.ofNat n)*(x))+(((d)*(0:Int))*(y))),(((Int.ofNat n)*(y))+((0:Int)*(x)))⟩:Zsqrtd d)=⟨((Int.ofNat n)*(x)),((Int.ofNat n)*(y))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.nsmul_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.nsmul_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.nsmul_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.nsmul_val
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.nsmul_val: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.nsmul_val"
