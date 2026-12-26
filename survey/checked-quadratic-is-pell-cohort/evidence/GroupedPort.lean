import Replay
import IsPellSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedIsPell
theorem isPell_norm {d:Int} {b:Zsqrtd d} : isPellClean b ↔ qmul b (qstar b)=qone d := by
  have C : Cert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun f0 _ => no (f0 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (y))) (rawMul (rawNeg (encode (y))) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (f3 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (y))) (mul_correct _ _ (neg_correct _ (decode_encode (y))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (rawNeg (encode (y)))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (t3 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (neg_correct _ (decode_encode (y)))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
  exact normProductCF C b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_norm
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_norm
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_norm"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_norm
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_norm: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_norm"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedIsPell
theorem isPell_iff_mem_unitary {d:Int} {b:Zsqrtd d} : isPellClean b ↔ qmul (qstar b) b=qone d ∧ qmul b (qstar b)=qone d := by
  have C : Cert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun f0 _ => no (f0 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (y))) (rawMul (rawNeg (encode (y))) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (f3 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (y))) (mul_correct _ _ (neg_correct _ (decode_encode (y))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (rawNeg (encode (y)))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (t3 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (neg_correct _ (decode_encode (y)))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
  exact unitaryCF C b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_iff_mem_unitary
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_iff_mem_unitary
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_iff_mem_unitary"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_iff_mem_unitary
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_iff_mem_unitary: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_iff_mem_unitary"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedIsPell
theorem isPell_star {d:Int} {b:Zsqrtd d} : isPellClean b ↔ isPellClean (qstar b) := by
  have C : Cert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun f0 _ => no (f0 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
    · intro x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (y))) (rawMul (rawNeg (encode (y))) (encode (x)))) (natCode 0) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (f3 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (y))) (mul_correct _ _ (neg_correct _ (decode_encode (y))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
    · intro d x y
      have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (rawNeg (encode (y)))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => no (t3 (encode x).pos (encode x).neg (encode d).pos (encode d).neg (encode y).pos (encode y).neg)))))
      exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (neg_correct _ (decode_encode (y)))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))))
  exact starCF C b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_star
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_star
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_star"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_star
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_star: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_star"
