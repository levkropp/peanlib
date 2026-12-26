import PellPriorReplay
import PellPropertySupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.CheckedPellProperty
theorem prop {d:Int} (a:Sol d) : Int.pow (sx a) 2-d*Int.pow (sy a) 2=1 := by
  have C : Cert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun f0 _ => no (f0 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (y))) (rawMul (rawNeg (encode (y))) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (y))) (mul_correct _ _ (neg_correct _ (decode_encode (y))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y hp
      have HP : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) (natCode 1) := (eqBridge _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))) (natCode_correct 1)).mpr hp
      have E : Eqv (rawMul (encode (x)) (encode (x))) (rawAdd (natCode 1) (rawMul (encode (d)) (rawMul (encode (y)) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => no (f4 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg HP))))))
      exact (mul_correct _ _ (decode_encode (x)) (decode_encode (x))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (natCode_correct 1) (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y))))))
    · intro d x y hp
      have HP : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) (natCode 1) := (eqBridge _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))) (natCode_correct 1)).mpr hp
      have E : Eqv (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (natCode 1))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 t5 => no (f5 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg HP)))))))
      exact (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (natCode_correct 1))))
    · intro n
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 t5 => no (t5 n)))))))
  exact propFull C a
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.prop
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.prop
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.prop"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.prop
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.prop: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.prop"
