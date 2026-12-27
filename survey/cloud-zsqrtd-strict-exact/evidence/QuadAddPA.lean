import Arithmetic
import SignedEncoding
import Mathlib.NumberTheory.Zsqrtd.Basic
namespace Peanlib.QuadClassRing
open Peanlib.SignedEncoding
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem q_int_add_assoc (a b c : Int) : (Int.add (Int.add a b) c) = (Int.add a (Int.add b c)) := by
  exact ((rawAdd_correct (rawAdd (encode a) (encode b)) (encode c)).trans (congrArg₂ Int.add ((rawAdd_correct (encode a) (encode b)).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))) (decode_encode c))).symm.trans (((eqv_iff (rawAdd (rawAdd (encode a) (encode b)) (encode c)) (rawAdd (encode a) (rawAdd (encode b) (encode c)))).mp (Replay.arithmetic.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)).trans ((rawAdd_correct (encode a) (rawAdd (encode b) (encode c))).trans (congrArg₂ Int.add (decode_encode a) ((rawAdd_correct (encode b) (encode c)).trans (congrArg₂ Int.add (decode_encode b) (decode_encode c))))))
#print axioms q_int_add_assoc
theorem q_int_add_comm (a b : Int) : (Int.add a b) = (Int.add b a) := by
  exact ((rawAdd_correct (encode a) (encode b)).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))).symm.trans (((eqv_iff (rawAdd (encode a) (encode b)) (rawAdd (encode b) (encode a))).mp (Replay.arithmetic.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawAdd_correct (encode b) (encode a)).trans (congrArg₂ Int.add (decode_encode b) (decode_encode a))))
#print axioms q_int_add_comm
theorem q_int_zero_add (a : Int) : (Int.add (Int.ofNat 0) a) = a := by
  exact ((rawAdd_correct (⟨0, 0⟩ : Code) (encode a)).trans (congrArg₂ Int.add (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl) (decode_encode a))).symm.trans (((eqv_iff (rawAdd (⟨0, 0⟩ : Code) (encode a)) (encode a)).mp (Replay.arithmetic.2.2.1 (encode a).pos (encode a).neg)).trans (decode_encode a))
#print axioms q_int_zero_add
theorem q_int_add_neg (a : Int) : (Int.add (Int.neg a) a) = (Int.ofNat 0) := by
  exact ((rawAdd_correct (rawNeg (encode a)) (encode a)).trans (congrArg₂ Int.add ((rawNeg_correct (encode a)).trans (congrArg Int.neg (decode_encode a))) (decode_encode a))).symm.trans (((eqv_iff (rawAdd (rawNeg (encode a)) (encode a)) (⟨0, 0⟩ : Code)).mp (Replay.arithmetic.2.2.2.1 (encode a).pos (encode a).neg)).trans (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))
#print axioms q_int_add_neg
theorem q_int_sub_self (a : Int) : (Int.add a (Int.neg a)) = (Int.ofNat 0) := by
  exact ((rawAdd_correct (encode a) (rawNeg (encode a))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (encode a)).trans (congrArg Int.neg (decode_encode a))))).symm.trans (((eqv_iff (rawAdd (encode a) (rawNeg (encode a))) (⟨0, 0⟩ : Code)).mp (Replay.arithmetic.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))
#print axioms q_int_sub_self
theorem q_int_sub_zero (a : Int) : (Int.add a (Int.neg (Int.ofNat 0))) = a := by
  exact ((rawAdd_correct (encode a) (rawNeg (⟨0, 0⟩ : Code))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (⟨0, 0⟩ : Code)).trans (congrArg Int.neg (show decode ((⟨0, 0⟩ : Code)) = Int.ofNat 0 from rfl))))).symm.trans (((eqv_iff (rawAdd (encode a) (rawNeg (⟨0, 0⟩ : Code))) (encode a)).mp (Replay.arithmetic.2.2.2.2.2.1 (encode a).pos (encode a).neg)).trans (decode_encode a))
#print axioms q_int_sub_zero
theorem q_int_sub_add_sub (a b c : Int) : (Int.add (Int.add a (Int.neg b)) (Int.add b (Int.neg c))) = (Int.add a (Int.neg c)) := by
  exact ((rawAdd_correct (rawAdd (encode a) (rawNeg (encode b))) (rawAdd (encode b) (rawNeg (encode c)))).trans (congrArg₂ Int.add ((rawAdd_correct (encode a) (rawNeg (encode b))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (encode b)).trans (congrArg Int.neg (decode_encode b))))) ((rawAdd_correct (encode b) (rawNeg (encode c))).trans (congrArg₂ Int.add (decode_encode b) ((rawNeg_correct (encode c)).trans (congrArg Int.neg (decode_encode c))))))).symm.trans (((eqv_iff (rawAdd (rawAdd (encode a) (rawNeg (encode b))) (rawAdd (encode b) (rawNeg (encode c)))) (rawAdd (encode a) (rawNeg (encode c)))).mp (Replay.arithmetic.2.2.2.2.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg)).trans ((rawAdd_correct (encode a) (rawNeg (encode c))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (encode c)).trans (congrArg Int.neg (decode_encode c))))))
#print axioms q_int_sub_add_sub
theorem q_int_neg_sub_swap (a b : Int) : (Int.neg (Int.add a (Int.neg b))) = (Int.add b (Int.neg a)) := by
  exact ((rawNeg_correct (rawAdd (encode a) (rawNeg (encode b)))).trans (congrArg Int.neg ((rawAdd_correct (encode a) (rawNeg (encode b))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (encode b)).trans (congrArg Int.neg (decode_encode b))))))).symm.trans (((eqv_iff (rawNeg (rawAdd (encode a) (rawNeg (encode b)))) (rawAdd (encode b) (rawNeg (encode a)))).mp (Replay.arithmetic.2.2.2.2.2.2.2.1 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans ((rawAdd_correct (encode b) (rawNeg (encode a))).trans (congrArg₂ Int.add (decode_encode b) ((rawNeg_correct (encode a)).trans (congrArg Int.neg (decode_encode a))))))
#print axioms q_int_neg_sub_swap
theorem q_int_sub_add_cancel (a b : Int) : (Int.add (Int.add a (Int.neg b)) b) = a := by
  exact ((rawAdd_correct (rawAdd (encode a) (rawNeg (encode b))) (encode b)).trans (congrArg₂ Int.add ((rawAdd_correct (encode a) (rawNeg (encode b))).trans (congrArg₂ Int.add (decode_encode a) ((rawNeg_correct (encode b)).trans (congrArg Int.neg (decode_encode b))))) (decode_encode b))).symm.trans (((eqv_iff (rawAdd (rawAdd (encode a) (rawNeg (encode b))) (encode b)) (encode a)).mp (Replay.arithmetic.2.2.2.2.2.2.2.2 (encode a).pos (encode a).neg (encode b).pos (encode b).neg)).trans (decode_encode a))
#print axioms q_int_sub_add_cancel
end Peanlib.QuadClassRing
