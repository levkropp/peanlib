import MulArithmetic
import SignedEncoding
import Mathlib.NumberTheory.Zsqrtd.Basic
namespace Peanlib.QuadClassRing
open Peanlib.SignedEncoding
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem q_int_mul_assoc (a b c : Int) : (Int.mul (Int.mul a b) c) = (Int.mul a (Int.mul b c)) := by
  exact ((rawMul_correct (rawMul (encode a) (encode b)) (encode c)).trans (congrArg₂ Int.mul ((rawMul_correct (encode a) (encode b)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode b))) (decode_encode c))).symm.trans (((eqv_iff (rawMul (rawMul (encode a) (encode b)) (encode c)) (rawMul (encode a) (rawMul (encode b) (encode c)))).mp (MulReplay.arithmetic.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)).trans ((rawMul_correct (encode a) (rawMul (encode b) (encode c))).trans (congrArg₂ Int.mul (decode_encode a) ((rawMul_correct (encode b) (encode c)).trans (congrArg₂ Int.mul (decode_encode b) (decode_encode c))))))
#print axioms q_int_mul_assoc
theorem q_int_mul_comm (a b : Int) : (Int.mul a b) = (Int.mul b a) := by
  exact ((rawMul_correct (encode a) (encode b)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode b))).symm.trans (((eqv_iff (rawMul (encode a) (encode b)) (rawMul (encode b) (encode a))).mp (MulReplay.arithmetic.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawMul_correct (encode b) (encode a)).trans (congrArg₂ Int.mul (decode_encode b) (decode_encode a))))
#print axioms q_int_mul_comm
theorem q_int_mul_add (a b c : Int) : (Int.mul a (Int.add b c)) = (Int.add (Int.mul a b) (Int.mul a c)) := by
  exact ((rawMul_correct (encode a) (rawAdd (encode b) (encode c))).trans (congrArg₂ Int.mul (decode_encode a) ((rawAdd_correct (encode b) (encode c)).trans (congrArg₂ Int.add (decode_encode b) (decode_encode c))))).symm.trans (((eqv_iff (rawMul (encode a) (rawAdd (encode b) (encode c))) (rawAdd (rawMul (encode a) (encode b)) (rawMul (encode a) (encode c)))).mp (MulReplay.arithmetic.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)).trans ((rawAdd_correct (rawMul (encode a) (encode b)) (rawMul (encode a) (encode c))).trans (congrArg₂ Int.add ((rawMul_correct (encode a) (encode b)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode b))) ((rawMul_correct (encode a) (encode c)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode c))))))
#print axioms q_int_mul_add
theorem q_int_add_mul (a b c : Int) : (Int.mul (Int.add a b) c) = (Int.add (Int.mul a c) (Int.mul b c)) := by
  exact ((rawMul_correct (rawAdd (encode a) (encode b)) (encode c)).trans (congrArg₂ Int.mul ((rawAdd_correct (encode a) (encode b)).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))) (decode_encode c))).symm.trans (((eqv_iff (rawMul (rawAdd (encode a) (encode b)) (encode c)) (rawAdd (rawMul (encode a) (encode c)) (rawMul (encode b) (encode c)))).mp (MulReplay.arithmetic.2.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)).trans ((rawAdd_correct (rawMul (encode a) (encode c)) (rawMul (encode b) (encode c))).trans (congrArg₂ Int.add ((rawMul_correct (encode a) (encode c)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode c))) ((rawMul_correct (encode b) (encode c)).trans (congrArg₂ Int.mul (decode_encode b) (decode_encode c))))))
#print axioms q_int_add_mul
theorem q_int_zero_mul (a : Int) : (Int.mul (Int.ofNat 0) a) = (Int.ofNat 0) := by
  exact ((rawMul_correct (⟨0, 0⟩ : Code) (encode a)).trans (congrArg₂ Int.mul (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl) (decode_encode a))).symm.trans (((eqv_iff (rawMul (⟨0, 0⟩ : Code) (encode a)) (⟨0, 0⟩ : Code)).mp (MulReplay.arithmetic.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))
#print axioms q_int_zero_mul
theorem q_int_mul_zero (a : Int) : (Int.mul a (Int.ofNat 0)) = (Int.ofNat 0) := by
  exact ((rawMul_correct (encode a) (⟨0, 0⟩ : Code)).trans (congrArg₂ Int.mul (decode_encode a) (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))).symm.trans (((eqv_iff (rawMul (encode a) (⟨0, 0⟩ : Code)) (⟨0, 0⟩ : Code)).mp (MulReplay.arithmetic.2.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))
#print axioms q_int_mul_zero
theorem q_int_one_mul (a : Int) : (Int.mul (Int.ofNat 1) a) = a := by
  exact ((rawMul_correct (⟨1, 0⟩ : Code) (encode a)).trans (congrArg₂ Int.mul (show decode ((⟨1, 0⟩ : Code)) = Int.ofNat 1 from rfl) (decode_encode a))).symm.trans (((eqv_iff (rawMul (⟨1, 0⟩ : Code) (encode a)) (encode a)).mp (MulReplay.arithmetic.2.2.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (decode_encode a))
#print axioms q_int_one_mul
theorem q_int_mul_one (a : Int) : (Int.mul a (Int.ofNat 1)) = a := by
  exact ((rawMul_correct (encode a) (⟨1, 0⟩ : Code)).trans (congrArg₂ Int.mul (decode_encode a) (show decode ((⟨1, 0⟩ : Code)) = Int.ofNat 1 from rfl))).symm.trans (((eqv_iff (rawMul (encode a) (⟨1, 0⟩ : Code)) (encode a)).mp (MulReplay.arithmetic.2.2.2.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (decode_encode a))
#print axioms q_int_mul_one
theorem q_int_mul_neg (a b : Int) : (Int.mul a (Int.neg b)) = (Int.neg (Int.mul a b)) := by
  exact ((rawMul_correct (encode a) (rawNeg (encode b))).trans (congrArg₂ Int.mul (decode_encode a) ((rawNeg_correct (encode b)).trans (congrArg Int.neg (decode_encode b))))).symm.trans (((eqv_iff (rawMul (encode a) (rawNeg (encode b))) (rawNeg (rawMul (encode a) (encode b)))).mp (MulReplay.arithmetic.2.2.2.2.2.2.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawNeg_correct (rawMul (encode a) (encode b))).trans (congrArg Int.neg ((rawMul_correct (encode a) (encode b)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode b))))))
#print axioms q_int_mul_neg
theorem q_int_neg_mul (a b : Int) : (Int.mul (Int.neg a) b) = (Int.neg (Int.mul a b)) := by
  exact ((rawMul_correct (rawNeg (encode a)) (encode b)).trans (congrArg₂ Int.mul ((rawNeg_correct (encode a)).trans (congrArg Int.neg (decode_encode a))) (decode_encode b))).symm.trans (((eqv_iff (rawMul (rawNeg (encode a)) (encode b)) (rawNeg (rawMul (encode a) (encode b)))).mp (MulReplay.arithmetic.2.2.2.2.2.2.2.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawNeg_correct (rawMul (encode a) (encode b))).trans (congrArg Int.neg ((rawMul_correct (encode a) (encode b)).trans (congrArg₂ Int.mul (decode_encode a) (decode_encode b))))))
#print axioms q_int_neg_mul
theorem q_int_neg_add (a b : Int) : (Int.neg (Int.add a b)) = (Int.add (Int.neg a) (Int.neg b)) := by
  exact ((rawNeg_correct (rawAdd (encode a) (encode b))).trans (congrArg Int.neg ((rawAdd_correct (encode a) (encode b)).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))))).symm.trans (((eqv_iff (rawNeg (rawAdd (encode a) (encode b))) (rawAdd (rawNeg (encode a)) (rawNeg (encode b)))).mp (MulReplay.arithmetic.2.2.2.2.2.2.2.2.2.2 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawAdd_correct (rawNeg (encode a)) (rawNeg (encode b))).trans (congrArg₂ Int.add ((rawNeg_correct (encode a)).trans (congrArg Int.neg (decode_encode a))) ((rawNeg_correct (encode b)).trans (congrArg Int.neg (decode_encode b))))))
#print axioms q_int_neg_add
end Peanlib.QuadClassRing
