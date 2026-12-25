import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem intZeroMul (x:Int) : 0*x=0 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.zero_mul (n+1))
theorem intZeroAdd (x:Int) : 0+x=x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl

theorem mul_star {d x y:Int} : qmul (⟨x,y⟩:Zsqrtd d) (qstar ⟨x,y⟩)=qsub (qmul (qint d x) (qint d x)) (qmul (qmul (qint d d) (qint d y)) (qint d y)) := by
  have h0 : (((x)*(x))+(((d)*(y))*(-(y))))=(((x)*(x))-(((d)*(y))*(y))) := by
    have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun f8 t8 => no (f8 (encode (x)).pos (encode (x)).neg (encode (d)).pos (encode (d)).neg (encode (y)).pos (encode (y)).neg))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
  have h1 : (((x)*(-(y)))+((y)*(x)))=(0:Int) := by
    have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun f8 t8 => no (t8 (encode (x)).pos (encode (x)).neg (encode (y)).pos (encode (y)).neg))))))))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  unfold qsub qmul qint qadd qneg qstar
  repeat first | rw [Int.mul_zero] | rw [intZeroMul] | rw [Int.add_zero] | rw [intZeroAdd] | rw [Int.neg_zero]
  change (⟨(((x)*(x))+(((d)*(y))*(-(y)))),(((x)*(-(y)))+((y)*(x)))⟩:Zsqrtd d)=⟨(((x)*(x))-(((d)*(y))*(y))),(0:Int)⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.mul_star
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.mul_star
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.mul_star"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.mul_star
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.mul_star: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.mul_star"
