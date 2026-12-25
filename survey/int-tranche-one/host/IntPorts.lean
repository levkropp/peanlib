import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Algebra.Group.Int.Defs
import IntTrancheReplays
import IntSemantic
import Lean.Util.CollectAxioms

namespace Peanlib.SignedEncoding
theorem int_tranche_int_neg_eq_neg (a : Int) (b : Int) : (-a) = (-b) → a = b := by
  intro h
  exact (eqBridge (encode a) (encode b) (decode_encode a) (decode_encode b)).mp (Replay_int_tranche_int_neg_eq_neg.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg ((eqBridge (rawNeg (encode a)) (rawNeg (encode b)) (neg_correct (encode a) (decode_encode a)) (neg_correct (encode b) (decode_encode b))).mpr h))

theorem int_tranche_int_pred_succ (a : Int) : ((a + (1 : Int)) + (-(1 : Int))) = a := by
  exact (eqBridge (rawAdd (rawAdd (encode a) (natCode 1)) (rawNeg (natCode 1))) (encode a) (add_correct (rawAdd (encode a) (natCode 1)) (rawNeg (natCode 1)) (add_correct (encode a) (natCode 1) (decode_encode a) (natCode_correct 1)) (neg_correct (natCode 1) (natCode_correct 1))) (decode_encode a)).mp (Replay_int_tranche_int_pred_succ.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_succ_pred (a : Int) : ((a + (-(1 : Int))) + (1 : Int)) = a := by
  exact (eqBridge (rawAdd (rawAdd (encode a) (rawNeg (natCode 1))) (natCode 1)) (encode a) (add_correct (rawAdd (encode a) (rawNeg (natCode 1))) (natCode 1) (add_correct (encode a) (rawNeg (natCode 1)) (decode_encode a) (neg_correct (natCode 1) (natCode_correct 1))) (natCode_correct 1)) (decode_encode a)).mp (Replay_int_tranche_int_succ_pred.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_neg_succ (a : Int) : (-(a + (1 : Int))) = ((-a) + (-(1 : Int))) := by
  exact (eqBridge (rawNeg (rawAdd (encode a) (natCode 1))) (rawAdd (rawNeg (encode a)) (rawNeg (natCode 1))) (neg_correct (rawAdd (encode a) (natCode 1)) (add_correct (encode a) (natCode 1) (decode_encode a) (natCode_correct 1))) (add_correct (rawNeg (encode a)) (rawNeg (natCode 1)) (neg_correct (encode a) (decode_encode a)) (neg_correct (natCode 1) (natCode_correct 1)))).mp (Replay_int_tranche_int_neg_succ.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_succ_neg_succ (a : Int) : ((-(a + (1 : Int))) + (1 : Int)) = (-a) := by
  exact (eqBridge (rawAdd (rawNeg (rawAdd (encode a) (natCode 1))) (natCode 1)) (rawNeg (encode a)) (add_correct (rawNeg (rawAdd (encode a) (natCode 1))) (natCode 1) (neg_correct (rawAdd (encode a) (natCode 1)) (add_correct (encode a) (natCode 1) (decode_encode a) (natCode_correct 1))) (natCode_correct 1)) (neg_correct (encode a) (decode_encode a))).mp (Replay_int_tranche_int_succ_neg_succ.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_neg_pred (a : Int) : (-(a + (-(1 : Int)))) = ((-a) + (1 : Int)) := by
  exact (eqBridge (rawNeg (rawAdd (encode a) (rawNeg (natCode 1)))) (rawAdd (rawNeg (encode a)) (natCode 1)) (neg_correct (rawAdd (encode a) (rawNeg (natCode 1))) (add_correct (encode a) (rawNeg (natCode 1)) (decode_encode a) (neg_correct (natCode 1) (natCode_correct 1)))) (add_correct (rawNeg (encode a)) (natCode 1) (neg_correct (encode a) (decode_encode a)) (natCode_correct 1))).mp (Replay_int_tranche_int_neg_pred.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_pred_neg_pred (a : Int) : ((-(a + (-(1 : Int)))) + (-(1 : Int))) = (-a) := by
  exact (eqBridge (rawAdd (rawNeg (rawAdd (encode a) (rawNeg (natCode 1)))) (rawNeg (natCode 1))) (rawNeg (encode a)) (add_correct (rawNeg (rawAdd (encode a) (rawNeg (natCode 1)))) (rawNeg (natCode 1)) (neg_correct (rawAdd (encode a) (rawNeg (natCode 1))) (add_correct (encode a) (rawNeg (natCode 1)) (decode_encode a) (neg_correct (natCode 1) (natCode_correct 1)))) (neg_correct (natCode 1) (natCode_correct 1))) (neg_correct (encode a) (decode_encode a))).mp (Replay_int_tranche_int_pred_neg_pred.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_pred_nat_succ (n : Nat) : (((Nat.succ n) : Int) + (-(1 : Int))) = ((n) : Int) := by
  exact (eqBridge (rawAdd (natCode (Nat.succ n)) (rawNeg (natCode 1))) (natCode (n)) (add_correct (natCode (Nat.succ n)) (rawNeg (natCode 1)) (natCode_correct (Nat.succ n)) (neg_correct (natCode 1) (natCode_correct 1))) (natCode_correct (n))).mp (Replay_int_tranche_int_pred_nat_succ.exportedNegative n)

theorem int_tranche_int_neg_nat_succ (n : Nat) : (-((Nat.succ n) : Int)) = ((-((n) : Int)) + (-(1 : Int))) := by
  exact (eqBridge (rawNeg (natCode (Nat.succ n))) (rawAdd (rawNeg (natCode (n))) (rawNeg (natCode 1))) (neg_correct (natCode (Nat.succ n)) (natCode_correct (Nat.succ n))) (add_correct (rawNeg (natCode (n))) (rawNeg (natCode 1)) (neg_correct (natCode (n)) (natCode_correct (n))) (neg_correct (natCode 1) (natCode_correct 1)))).mp (Replay_int_tranche_int_neg_nat_succ.exportedNegative n)

theorem int_tranche_int_succ_neg_natcast_succ (n : Nat) : ((-((Nat.succ n) : Int)) + (1 : Int)) = (-((n) : Int)) := by
  exact (eqBridge (rawAdd (rawNeg (natCode (Nat.succ n))) (natCode 1)) (rawNeg (natCode (n))) (add_correct (rawNeg (natCode (Nat.succ n))) (natCode 1) (neg_correct (natCode (Nat.succ n)) (natCode_correct (Nat.succ n))) (natCode_correct 1)) (neg_correct (natCode (n)) (natCode_correct (n)))).mp (Replay_int_tranche_int_succ_neg_natcast_succ.exportedNegative n)

theorem int_tranche_int_lt_succ_self (a : Int) : a < (a + (1 : Int)) := by
  exact (ltBridge (encode a) (rawAdd (encode a) (natCode 1)) (decode_encode a) (add_correct (encode a) (natCode 1) (decode_encode a) (natCode_correct 1))).mp (Replay_int_tranche_int_lt_succ_self.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_pred_self_lt (a : Int) : (a + (-(1 : Int))) < a := by
  exact (ltBridge (rawAdd (encode a) (rawNeg (natCode 1))) (encode a) (add_correct (encode a) (rawNeg (natCode 1)) (decode_encode a) (neg_correct (natCode 1) (natCode_correct 1))) (decode_encode a)).mp (Replay_int_tranche_int_pred_self_lt.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_succ_natcast_pos (n : Nat) : (0 : Int) < (((n) : Int) + (1 : Int)) := by
  exact (ltBridge (natCode 0) (rawAdd (natCode (n)) (natCode 1)) (natCode_correct 0) (add_correct (natCode (n)) (natCode 1) (natCode_correct (n)) (natCode_correct 1))).mp (Replay_int_tranche_int_succ_natcast_pos.exportedNegative n)

theorem int_tranche_int_nsmul_eq_mul (n : Nat) (a : Int) : (((n) : Int) * a) = (((n) : Int) * a) := by
  exact (eqBridge (rawMul (natCode (n)) (encode a)) (rawMul (natCode (n)) (encode a)) (mul_correct (natCode (n)) (encode a) (natCode_correct (n)) (decode_encode a)) (mul_correct (natCode (n)) (encode a) (natCode_correct (n)) (decode_encode a))).mp (Replay_int_tranche_int_nsmul_eq_mul.exportedNegative n (encode a).pos (encode a).neg)

theorem int_tranche_int_zsmul_eq_mul (a : Int) (b : Int) : (a * b) = (a * b) := by
  exact (eqBridge (rawMul (encode a) (encode b)) (rawMul (encode a) (encode b)) (mul_correct (encode a) (encode b) (decode_encode a) (decode_encode b)) (mul_correct (encode a) (encode b) (decode_encode a) (decode_encode b))).mp (Replay_int_tranche_int_zsmul_eq_mul.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg)

theorem int_tranche_zsmul_int_int (a : Int) (b : Int) : (a * b) = (a * b) := by
  exact (eqBridge (rawMul (encode a) (encode b)) (rawMul (encode a) (encode b)) (mul_correct (encode a) (encode b) (decode_encode a) (decode_encode b)) (mul_correct (encode a) (encode b) (decode_encode a) (decode_encode b))).mp (Replay_int_tranche_zsmul_int_int.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg)

theorem int_tranche_zsmul_int_one (a : Int) : (a * (1 : Int)) = a := by
  exact (eqBridge (rawMul (encode a) (natCode 1)) (encode a) (mul_correct (encode a) (natCode 1) (decode_encode a) (natCode_correct 1)) (decode_encode a)).mp (Replay_int_tranche_zsmul_int_one.exportedNegative (encode a).pos (encode a).neg)

theorem int_tranche_int_ofnat_injective : Function.Injective Int.ofNat := by
  intro n m h
  exact Replay_int_tranche_int_ofnat_injective.exportedNegative n m ((eqBridge (natCode n) (natCode m)
      (natCode_correct n) (natCode_correct m)).mpr h)

theorem int_tranche_int_ofnat_add_negsucc_of_ge_gap (n : Nat) (m : Nat) : ((((Nat.succ n) : Int) + ((m) : Int)) + (-((Nat.succ n) : Int))) = ((m) : Int) := by
  exact (eqBridge (rawAdd (rawAdd (natCode (Nat.succ n)) (natCode (m))) (rawNeg (natCode (Nat.succ n)))) (natCode (m)) (add_correct (rawAdd (natCode (Nat.succ n)) (natCode (m))) (rawNeg (natCode (Nat.succ n))) (add_correct (natCode (Nat.succ n)) (natCode (m)) (natCode_correct (Nat.succ n)) (natCode_correct (m))) (neg_correct (natCode (Nat.succ n)) (natCode_correct (Nat.succ n)))) (natCode_correct (m))).mp (Replay_int_tranche_int_ofnat_add_negsucc_of_ge.exportedNegative n m)
theorem int_tranche_int_ofnat_add_negsucc_of_ge {m n : Nat} (h : n.succ ≤ m) :
    Int.ofNat m + Int.negSucc n = Int.ofNat (m - n.succ) := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have hk : m - n.succ = k := by
    rw [← e, add_sub_cancel_left_cf]
  have hs : ((n.succ : Nat) : Int) = (n.succ : Int) := rfl
  have hsum : ((n.succ + k : Nat) : Int) = (n.succ : Int) + (k : Int) := rfl
  have hneg : Int.negSucc n = -(n.succ : Int) := rfl
  rw [hk, ← e]
  change ((n.succ + k : Nat) : Int) + Int.negSucc n = (k : Int)
  rw [hsum, hneg]
  exact int_tranche_int_ofnat_add_negsucc_of_ge_gap n k

theorem int_tranche_int_natcast_pred_of_pos {n : Nat} (h : 0 < n) :
    ((n - 1 : Nat) : Int) = (n : Int) - 1 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n =>
    exact (int_tranche_int_pred_nat_succ n).symm
end Peanlib.SignedEncoding

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.neg_eq_neg
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_neg_eq_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.neg_eq_neg"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_neg_eq_neg
  unless ax.isEmpty do throwError "Axioms in Int.neg_eq_neg: {ax}"
  logInfo "exact zero-axiom: Int.neg_eq_neg"
  let s ← getConstInfo ``Int.pred_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_pred_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.pred_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_pred_succ
  unless ax.isEmpty do throwError "Axioms in Int.pred_succ: {ax}"
  logInfo "exact zero-axiom: Int.pred_succ"
  let s ← getConstInfo ``Int.succ_pred
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_succ_pred
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.succ_pred"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_succ_pred
  unless ax.isEmpty do throwError "Axioms in Int.succ_pred: {ax}"
  logInfo "exact zero-axiom: Int.succ_pred"
  let s ← getConstInfo ``Int.neg_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_neg_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.neg_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_neg_succ
  unless ax.isEmpty do throwError "Axioms in Int.neg_succ: {ax}"
  logInfo "exact zero-axiom: Int.neg_succ"
  let s ← getConstInfo ``Int.succ_neg_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_succ_neg_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.succ_neg_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_succ_neg_succ
  unless ax.isEmpty do throwError "Axioms in Int.succ_neg_succ: {ax}"
  logInfo "exact zero-axiom: Int.succ_neg_succ"
  let s ← getConstInfo ``Int.neg_pred
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_neg_pred
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.neg_pred"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_neg_pred
  unless ax.isEmpty do throwError "Axioms in Int.neg_pred: {ax}"
  logInfo "exact zero-axiom: Int.neg_pred"
  let s ← getConstInfo ``Int.pred_neg_pred
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_pred_neg_pred
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.pred_neg_pred"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_pred_neg_pred
  unless ax.isEmpty do throwError "Axioms in Int.pred_neg_pred: {ax}"
  logInfo "exact zero-axiom: Int.pred_neg_pred"
  let s ← getConstInfo ``Int.pred_nat_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_pred_nat_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.pred_nat_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_pred_nat_succ
  unless ax.isEmpty do throwError "Axioms in Int.pred_nat_succ: {ax}"
  logInfo "exact zero-axiom: Int.pred_nat_succ"
  let s ← getConstInfo ``Int.neg_nat_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_neg_nat_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.neg_nat_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_neg_nat_succ
  unless ax.isEmpty do throwError "Axioms in Int.neg_nat_succ: {ax}"
  logInfo "exact zero-axiom: Int.neg_nat_succ"
  let s ← getConstInfo ``Int.succ_neg_natCast_succ
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_succ_neg_natcast_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.succ_neg_natCast_succ"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_succ_neg_natcast_succ
  unless ax.isEmpty do throwError "Axioms in Int.succ_neg_natCast_succ: {ax}"
  logInfo "exact zero-axiom: Int.succ_neg_natCast_succ"
  let s ← getConstInfo ``Int.lt_succ_self
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_lt_succ_self
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.lt_succ_self"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_lt_succ_self
  unless ax.isEmpty do throwError "Axioms in Int.lt_succ_self: {ax}"
  logInfo "exact zero-axiom: Int.lt_succ_self"
  let s ← getConstInfo ``Int.pred_self_lt
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_pred_self_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.pred_self_lt"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_pred_self_lt
  unless ax.isEmpty do throwError "Axioms in Int.pred_self_lt: {ax}"
  logInfo "exact zero-axiom: Int.pred_self_lt"
  let s ← getConstInfo ``Int.succ_natCast_pos
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_succ_natcast_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.succ_natCast_pos"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_succ_natcast_pos
  unless ax.isEmpty do throwError "Axioms in Int.succ_natCast_pos: {ax}"
  logInfo "exact zero-axiom: Int.succ_natCast_pos"
  let s ← getConstInfo ``Int.nsmul_eq_mul
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_nsmul_eq_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.nsmul_eq_mul"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_nsmul_eq_mul
  unless ax.isEmpty do throwError "Axioms in Int.nsmul_eq_mul: {ax}"
  logInfo "exact zero-axiom: Int.nsmul_eq_mul"
  let s ← getConstInfo ``Int.zsmul_eq_mul
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_zsmul_eq_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.zsmul_eq_mul"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_zsmul_eq_mul
  unless ax.isEmpty do throwError "Axioms in Int.zsmul_eq_mul: {ax}"
  logInfo "exact zero-axiom: Int.zsmul_eq_mul"
  let s ← getConstInfo ``zsmul_int_int
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_zsmul_int_int
  unless ← isDefEq s.type t.type do throwError "Type mismatch: zsmul_int_int"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_zsmul_int_int
  unless ax.isEmpty do throwError "Axioms in zsmul_int_int: {ax}"
  logInfo "exact zero-axiom: zsmul_int_int"
  let s ← getConstInfo ``zsmul_int_one
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_zsmul_int_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: zsmul_int_one"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_zsmul_int_one
  unless ax.isEmpty do throwError "Axioms in zsmul_int_one: {ax}"
  logInfo "exact zero-axiom: zsmul_int_one"
  let s ← getConstInfo ``Int.ofNat_injective
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_ofnat_injective
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ofNat_injective"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_ofnat_injective
  unless ax.isEmpty do throwError "Axioms in Int.ofNat_injective: {ax}"
  logInfo "exact zero-axiom: Int.ofNat_injective"
  let s ← getConstInfo ``Int.ofNat_add_negSucc_of_ge
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_ofnat_add_negsucc_of_ge
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ofNat_add_negSucc_of_ge"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_ofnat_add_negsucc_of_ge
  unless ax.isEmpty do throwError "Axioms in Int.ofNat_add_negSucc_of_ge: {ax}"
  logInfo "exact zero-axiom: Int.ofNat_add_negSucc_of_ge"
  let s ← getConstInfo ``Int.natCast_pred_of_pos
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_tranche_int_natcast_pred_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natCast_pred_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_tranche_int_natcast_pred_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.natCast_pred_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.natCast_pred_of_pos"
