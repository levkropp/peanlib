import BinarySemantic
import BinaryAutoReplays
import Lean.Util.CollectAxioms

namespace Peanlib.BinaryNat
open Peanlib.SignedEncoding
theorem binary_auto_posnum_one_add (x0:PosNum) : ((PosNum.add PosNum.one x0) = (PosNum.succ x0)) := by
  exact (eqP (PosNum.add PosNum.one x0) (PosNum.succ x0) (pAddVal PosNum.one x0 rfl rfl) (pSuccVal x0 rfl)).mp (Replay_binary_auto_2bc746722670b31a.exportedNegative (pVal x0))

theorem binary_auto_posnum_add_one (x0:PosNum) : ((PosNum.add x0 PosNum.one) = (PosNum.succ x0)) := by
  exact (eqP (PosNum.add x0 PosNum.one) (PosNum.succ x0) (pAddVal x0 PosNum.one rfl rfl) (pSuccVal x0 rfl)).mp (Replay_binary_auto_562972cb825456ac.exportedNegative (pVal x0))

theorem binary_auto_posnum_add_succ (x0:PosNum) (x1:PosNum) : ((PosNum.add x0 (PosNum.succ x1)) = (PosNum.succ (PosNum.add x0 x1))) := by
  exact (eqP (PosNum.add x0 (PosNum.succ x1)) (PosNum.succ (PosNum.add x0 x1)) (pAddVal x0 (PosNum.succ x1) rfl (pSuccVal x1 rfl)) (pSuccVal (PosNum.add x0 x1) (pAddVal x0 x1 rfl rfl))).mp (Replay_binary_auto_a6e435f85607f205.exportedNegative (pVal x0) (pVal x1))

theorem binary_auto_posnum_bit0_of_bit0 (x0:PosNum) : ((PosNum.add x0 x0) = (PosNum.bit0 x0)) := by
  exact (eqP (PosNum.add x0 x0) (PosNum.bit0 x0) (pAddVal x0 x0 rfl rfl) (pBit0Val x0 rfl)).mp (Replay_binary_auto_3602e19d0f11d31c.exportedNegative (pVal x0))

theorem binary_auto_posnum_bit1_of_bit1 (x0:PosNum) : ((PosNum.add (PosNum.add x0 x0) PosNum.one) = (PosNum.bit1 x0)) := by
  exact (eqP (PosNum.add (PosNum.add x0 x0) PosNum.one) (PosNum.bit1 x0) (pAddVal (PosNum.add x0 x0) PosNum.one (pAddVal x0 x0 rfl rfl) rfl) (pBit1Val x0 rfl)).mp (Replay_binary_auto_7f97a0bd183933c5.exportedNegative (pVal x0))

theorem binary_auto_posnum_cmp_to_nat_lemma (x0:PosNum) (x1:PosNum) : (((pVal x0) < (pVal x1)) → ((pVal (PosNum.bit1 x0)) < (pVal (PosNum.bit0 x1)))) := by
  exact (impBridge (ltNat (pVal x0) (pVal x1) rfl rfl) (ltNat (pVal (PosNum.bit1 x0)) (pVal (PosNum.bit0 x1)) (pBit1Val x0 rfl) (pBit0Val x1 rfl))).mp (Replay_binary_auto_848006c9ffc57df3.exportedNegative (pVal x0) (pVal x1))

theorem binary_auto_num_add_zero (x0:Num) : ((Num.add x0 Num.zero) = x0) := by
  exact (eqN (Num.add x0 Num.zero) x0 (nAddVal x0 Num.zero rfl rfl) rfl).mp (Replay_binary_auto_2ce2c198ec3bfe60.exportedNegative (nVal x0))

theorem binary_auto_num_zero_add (x0:Num) : ((Num.add Num.zero x0) = x0) := by
  exact (eqN (Num.add Num.zero x0) x0 (nAddVal Num.zero x0 rfl rfl) rfl).mp (Replay_binary_auto_66ca3322f70f0f5e.exportedNegative (nVal x0))

theorem binary_auto_num_add_one (x0:Num) : ((Num.add x0 (Num.pos PosNum.one)) = (Num.succ x0)) := by
  exact (eqN (Num.add x0 (Num.pos PosNum.one)) (Num.succ x0) (nAddVal x0 (Num.pos PosNum.one) rfl rfl) (nSuccVal x0 rfl)).mp (Replay_binary_auto_562972cb825456ac.exportedNegative (nVal x0))

theorem binary_auto_num_add_succ (x0:Num) (x1:Num) : ((Num.add x0 (Num.succ x1)) = (Num.succ (Num.add x0 x1))) := by
  exact (eqN (Num.add x0 (Num.succ x1)) (Num.succ (Num.add x0 x1)) (nAddVal x0 (Num.succ x1) rfl (nSuccVal x1 rfl)) (nSuccVal (Num.add x0 x1) (nAddVal x0 x1 rfl rfl))).mp (Replay_binary_auto_a6e435f85607f205.exportedNegative (nVal x0) (nVal x1))

theorem binary_auto_num_bit0_of_bit0 (x0:Num) : ((Num.add x0 x0) = (Num.bit0 x0)) := by
  exact (eqN (Num.add x0 x0) (Num.bit0 x0) (nAddVal x0 x0 rfl rfl) (nBit0Val x0 rfl)).mp (Replay_binary_auto_3602e19d0f11d31c.exportedNegative (nVal x0))

theorem binary_auto_num_bit1_of_bit1 (x0:Num) : ((Num.add (Num.add x0 x0) (Num.pos PosNum.one)) = (Num.bit1 x0)) := by
  exact (eqN (Num.add (Num.add x0 x0) (Num.pos PosNum.one)) (Num.bit1 x0) (nAddVal (Num.add x0 x0) (Num.pos PosNum.one) (nAddVal x0 x0 rfl rfl) rfl) (nBit1Val x0 rfl)).mp (Replay_binary_auto_7f97a0bd183933c5.exportedNegative (nVal x0))

theorem binary_auto_num_bit1_succ (x0:Num) : ((Num.succ (Num.bit1 x0)) = (Num.bit0 (Num.succ x0))) := by
  exact (eqN (Num.succ (Num.bit1 x0)) (Num.bit0 (Num.succ x0)) (nSuccVal (Num.bit1 x0) (nBit1Val x0 rfl)) (nBit0Val (Num.succ x0) (nSuccVal x0 rfl))).mp (Replay_binary_auto_3bba2e21c92efea2.exportedNegative (nVal x0))

theorem binary_auto_posnum_cast_to_num (x0:PosNum) : ((@castPosNum Num _ _ x0) = (Num.pos x0)) := by
  exact (eqN (@castPosNum Num _ _ x0) (Num.pos x0) (pCastNumVal' x0 rfl) rfl).mp (Replay_binary_auto_36d2b4d44efeaf70.exportedNegative (pVal x0))
end Peanlib.BinaryNat

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``PosNum.one_add
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_one_add
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.one_add"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_one_add
  unless ax.isEmpty do throwError "Axioms in PosNum.one_add: {ax}"
  logInfo "exact zero-axiom: PosNum.one_add"
  let s ← getConstInfo ``PosNum.add_one
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.add_one"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_add_one
  unless ax.isEmpty do throwError "Axioms in PosNum.add_one: {ax}"
  logInfo "exact zero-axiom: PosNum.add_one"
  let s ← getConstInfo ``PosNum.add_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_add_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.add_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_add_succ
  unless ax.isEmpty do throwError "Axioms in PosNum.add_succ: {ax}"
  logInfo "exact zero-axiom: PosNum.add_succ"
  let s ← getConstInfo ``PosNum.bit0_of_bit0
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_bit0_of_bit0
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.bit0_of_bit0"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_bit0_of_bit0
  unless ax.isEmpty do throwError "Axioms in PosNum.bit0_of_bit0: {ax}"
  logInfo "exact zero-axiom: PosNum.bit0_of_bit0"
  let s ← getConstInfo ``PosNum.bit1_of_bit1
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_bit1_of_bit1
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.bit1_of_bit1"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_bit1_of_bit1
  unless ax.isEmpty do throwError "Axioms in PosNum.bit1_of_bit1: {ax}"
  logInfo "exact zero-axiom: PosNum.bit1_of_bit1"
  let s ← getConstInfo ``PosNum.cmp_to_nat_lemma
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_cmp_to_nat_lemma
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.cmp_to_nat_lemma"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_cmp_to_nat_lemma
  unless ax.isEmpty do throwError "Axioms in PosNum.cmp_to_nat_lemma: {ax}"
  logInfo "exact zero-axiom: PosNum.cmp_to_nat_lemma"
  let s ← getConstInfo ``Num.add_zero
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_add_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.add_zero"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_add_zero
  unless ax.isEmpty do throwError "Axioms in Num.add_zero: {ax}"
  logInfo "exact zero-axiom: Num.add_zero"
  let s ← getConstInfo ``Num.zero_add
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_zero_add
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.zero_add"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_zero_add
  unless ax.isEmpty do throwError "Axioms in Num.zero_add: {ax}"
  logInfo "exact zero-axiom: Num.zero_add"
  let s ← getConstInfo ``Num.add_one
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.add_one"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_add_one
  unless ax.isEmpty do throwError "Axioms in Num.add_one: {ax}"
  logInfo "exact zero-axiom: Num.add_one"
  let s ← getConstInfo ``Num.add_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_add_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.add_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_add_succ
  unless ax.isEmpty do throwError "Axioms in Num.add_succ: {ax}"
  logInfo "exact zero-axiom: Num.add_succ"
  let s ← getConstInfo ``Num.bit0_of_bit0
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_bit0_of_bit0
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.bit0_of_bit0"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_bit0_of_bit0
  unless ax.isEmpty do throwError "Axioms in Num.bit0_of_bit0: {ax}"
  logInfo "exact zero-axiom: Num.bit0_of_bit0"
  let s ← getConstInfo ``Num.bit1_of_bit1
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_bit1_of_bit1
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.bit1_of_bit1"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_bit1_of_bit1
  unless ax.isEmpty do throwError "Axioms in Num.bit1_of_bit1: {ax}"
  logInfo "exact zero-axiom: Num.bit1_of_bit1"
  let s ← getConstInfo ``Num.bit1_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_num_bit1_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.bit1_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_num_bit1_succ
  unless ax.isEmpty do throwError "Axioms in Num.bit1_succ: {ax}"
  logInfo "exact zero-axiom: Num.bit1_succ"
  let s ← getConstInfo ``PosNum.cast_to_num
  let t ← getConstInfo ``Peanlib.BinaryNat.binary_auto_posnum_cast_to_num
  unless ← isDefEq s.type t.type do throwError "Type mismatch: PosNum.cast_to_num"
  let ax ← collectAxioms ``Peanlib.BinaryNat.binary_auto_posnum_cast_to_num
  unless ax.isEmpty do throwError "Axioms in PosNum.cast_to_num: {ax}"
  logInfo "exact zero-axiom: PosNum.cast_to_num"
