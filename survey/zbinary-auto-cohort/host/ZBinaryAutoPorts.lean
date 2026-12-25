import ZBinarySemantic
import ZBinaryAutoReplays
import Lean.Util.CollectAxioms

namespace Peanlib.BinaryNat
open Peanlib.SignedEncoding
theorem zbinary_auto_num_zneg_toznum (x0:Num) : ((-(Num.toZNum x0)) = (Num.toZNumNeg x0)) := by
  exact (zEq (-(Num.toZNum x0)) (Num.toZNumNeg x0) (rawNeg (natCode (nVal x0))) (rawNeg (natCode (nVal x0))) (zNegVal (Num.toZNum x0) (natCode (nVal x0)) (toZVal' x0 rfl)) (toZNVal' x0 rfl)).mp (Replay_zbinary_auto_316f0fb2ad6c77e6.exportedNegative (nVal x0))

theorem zbinary_auto_num_zneg_toznumneg (x0:Num) : ((-(Num.toZNumNeg x0)) = (Num.toZNum x0)) := by
  exact (zEq (-(Num.toZNumNeg x0)) (Num.toZNum x0) (rawNeg (rawNeg (natCode (nVal x0)))) (natCode (nVal x0)) (zNegVal (Num.toZNumNeg x0) (rawNeg (natCode (nVal x0))) (toZNVal' x0 rfl)) (toZVal' x0 rfl)).mp (Replay_zbinary_auto_0f8b5870a2722bbd.exportedNegative (nVal x0))

theorem zbinary_auto_num_toznum_inj (x0:Num) (x1:Num) : (((Num.toZNum x0) = (Num.toZNum x1)) ↔ (x0 = x1)) := by
  exact (iffBridge (zEq (Num.toZNum x0) (Num.toZNum x1) (natCode (nVal x0)) (natCode (nVal x1)) (toZVal' x0 rfl) (toZVal' x1 rfl)) (eqN x0 x1 rfl rfl)).mp (Replay_zbinary_auto_8cc055f820315be7.exportedNegative (nVal x0) (nVal x1))

theorem zbinary_auto_znum_neg_zero  : ((-ZNum.zero) = ZNum.zero) := by
  exact (zEq (-ZNum.zero) ZNum.zero (rawNeg (natCode 0)) (natCode 0) (zNegVal ZNum.zero (natCode 0) zeroZVal) zeroZVal).mp (Replay_zbinary_auto_d57e018bdf190541.exportedNegative )

theorem zbinary_auto_znum_zneg_pos (x0:PosNum) : ((-(ZNum.pos x0)) = (ZNum.neg x0)) := by
  exact (zEq (-(ZNum.pos x0)) (ZNum.neg x0) (rawNeg (natCode (pVal x0))) (rawNeg (natCode (pVal x0))) (zNegVal (ZNum.pos x0) (natCode (pVal x0)) (zpVal x0 rfl)) (znVal x0 rfl)).mp (Replay_zbinary_auto_316f0fb2ad6c77e6.exportedNegative (pVal x0))

theorem zbinary_auto_znum_zneg_neg (x0:PosNum) : ((-(ZNum.neg x0)) = (ZNum.pos x0)) := by
  exact (zEq (-(ZNum.neg x0)) (ZNum.pos x0) (rawNeg (rawNeg (natCode (pVal x0)))) (natCode (pVal x0)) (zNegVal (ZNum.neg x0) (rawNeg (natCode (pVal x0))) (znVal x0 rfl)) (zpVal x0 rfl)).mp (Replay_zbinary_auto_0f8b5870a2722bbd.exportedNegative (pVal x0))

theorem zbinary_auto_znum_zneg_zneg (x0:ZNum) : ((-(-x0)) = x0) := by
  exact (zEq (-(-x0)) x0 (rawNeg (rawNeg (zCode x0))) (zCode x0) (zNegVal (-x0) (rawNeg (zCode x0)) (zNegVal x0 (zCode x0) rfl)) rfl).mp (Replay_zbinary_auto_8268a28458e7f532.exportedNegative (zCode x0).pos (zCode x0).neg)

theorem zbinary_auto_znum_zneg_bit1 (x0:ZNum) : ((-(ZNum.bit1 x0)) = (ZNum.bitm1 (-x0))) := by
  exact (zEq (-(ZNum.bit1 x0)) (ZNum.bitm1 (-x0)) (rawNeg (rawAdd (rawAdd (zCode x0) (zCode x0)) (natCode 1))) (rawAdd (rawAdd (rawNeg (zCode x0)) (rawNeg (zCode x0))) (rawNeg (natCode 1))) (zNegVal (ZNum.bit1 x0) (rawAdd (rawAdd (zCode x0) (zCode x0)) (natCode 1)) (zBit1Val x0 (zCode x0) rfl)) (zBitm1Val (-x0) (rawNeg (zCode x0)) (zNegVal x0 (zCode x0) rfl))).mp (Replay_zbinary_auto_ca3139fbcf285318.exportedNegative (zCode x0).pos (zCode x0).neg)

theorem zbinary_auto_znum_zneg_bitm1 (x0:ZNum) : ((-(ZNum.bitm1 x0)) = (ZNum.bit1 (-x0))) := by
  exact (zEq (-(ZNum.bitm1 x0)) (ZNum.bit1 (-x0)) (rawNeg (rawAdd (rawAdd (zCode x0) (zCode x0)) (rawNeg (natCode 1)))) (rawAdd (rawAdd (rawNeg (zCode x0)) (rawNeg (zCode x0))) (natCode 1)) (zNegVal (ZNum.bitm1 x0) (rawAdd (rawAdd (zCode x0) (zCode x0)) (rawNeg (natCode 1))) (zBitm1Val x0 (zCode x0) rfl)) (zBit1Val (-x0) (rawNeg (zCode x0)) (zNegVal x0 (zCode x0) rfl))).mp (Replay_zbinary_auto_036744bf6374d9d7.exportedNegative (zCode x0).pos (zCode x0).neg)

theorem zbinary_auto_znum_zneg_succ (x0:ZNum) : ((-(ZNum.succ x0)) = (ZNum.pred (-x0))) := by
  exact (zEq (-(ZNum.succ x0)) (ZNum.pred (-x0)) (rawNeg (rawAdd (zCode x0) (natCode 1))) (rawAdd (rawNeg (zCode x0)) (rawNeg (natCode 1))) (zNegVal (ZNum.succ x0) (rawAdd (zCode x0) (natCode 1)) (zSuccVal x0 (zCode x0) rfl)) (zPredVal (-x0) (rawNeg (zCode x0)) (zNegVal x0 (zCode x0) rfl))).mp (Replay_zbinary_auto_fcdc6df0b39efee1.exportedNegative (zCode x0).pos (zCode x0).neg)

theorem zbinary_auto_znum_zneg_pred (x0:ZNum) : ((-(ZNum.pred x0)) = (ZNum.succ (-x0))) := by
  exact (zEq (-(ZNum.pred x0)) (ZNum.succ (-x0)) (rawNeg (rawAdd (zCode x0) (rawNeg (natCode 1)))) (rawAdd (rawNeg (zCode x0)) (natCode 1)) (zNegVal (ZNum.pred x0) (rawAdd (zCode x0) (rawNeg (natCode 1))) (zPredVal x0 (zCode x0) rfl)) (zSuccVal (-x0) (rawNeg (zCode x0)) (zNegVal x0 (zCode x0) rfl))).mp (Replay_zbinary_auto_cea571b23599912b.exportedNegative (zCode x0).pos (zCode x0).neg)

theorem zbinary_auto_num_toznum_succ (x0:Num) : ((Num.toZNum (Num.succ x0)) = (ZNum.succ (Num.toZNum x0))) := by
  exact (zEq (Num.toZNum (Num.succ x0)) (ZNum.succ (Num.toZNum x0)) (natCode ((nVal x0)+1)) (rawAdd (natCode (nVal x0)) (natCode 1)) (toZVal' (Num.succ x0) (nSuccVal x0 rfl)) (zSuccVal (Num.toZNum x0) (natCode (nVal x0)) (toZVal' x0 rfl))).mp (Replay_zbinary_auto_421faf6b15994a3e.exportedNegative (nVal x0))

theorem zbinary_auto_num_toznumneg_succ (x0:Num) : ((Num.toZNumNeg (Num.succ x0)) = (ZNum.pred (Num.toZNumNeg x0))) := by
  exact (zEq (Num.toZNumNeg (Num.succ x0)) (ZNum.pred (Num.toZNumNeg x0)) (rawNeg (natCode ((nVal x0)+1))) (rawAdd (rawNeg (natCode (nVal x0))) (rawNeg (natCode 1))) (toZNVal' (Num.succ x0) (nSuccVal x0 rfl)) (zPredVal (Num.toZNumNeg x0) (rawNeg (natCode (nVal x0))) (toZNVal' x0 rfl))).mp (Replay_zbinary_auto_abbe32ecd8c5808f.exportedNegative (nVal x0))

theorem zbinary_auto_num_pred_succ (x0:ZNum) : ((ZNum.succ (ZNum.pred x0)) = x0) := by
  exact (zEq (ZNum.succ (ZNum.pred x0)) x0 (rawAdd (rawAdd (zCode x0) (rawNeg (natCode 1))) (natCode 1)) (zCode x0) (zSuccVal (ZNum.pred x0) (rawAdd (zCode x0) (rawNeg (natCode 1))) (zPredVal x0 (zCode x0) rfl)) rfl).mp (Replay_zbinary_auto_955b4a25eb072634.exportedNegative (zCode x0).pos (zCode x0).neg)
end Peanlib.BinaryNat

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Num.zneg_toZNum
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_zneg_toznum
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.zneg_toZNum"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_zneg_toznum
  unless ax.isEmpty do throwError "Axioms in Num.zneg_toZNum: {ax}"
  logInfo "exact zero-axiom: Num.zneg_toZNum"
  let s ← getConstInfo ``Num.zneg_toZNumNeg
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_zneg_toznumneg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.zneg_toZNumNeg"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_zneg_toznumneg
  unless ax.isEmpty do throwError "Axioms in Num.zneg_toZNumNeg: {ax}"
  logInfo "exact zero-axiom: Num.zneg_toZNumNeg"
  let s ← getConstInfo ``Num.toZNum_inj
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_toznum_inj
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.toZNum_inj"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_toznum_inj
  unless ax.isEmpty do throwError "Axioms in Num.toZNum_inj: {ax}"
  logInfo "exact zero-axiom: Num.toZNum_inj"
  let s ← getConstInfo ``ZNum.neg_zero
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_neg_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.neg_zero"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_neg_zero
  unless ax.isEmpty do throwError "Axioms in ZNum.neg_zero: {ax}"
  logInfo "exact zero-axiom: ZNum.neg_zero"
  let s ← getConstInfo ``ZNum.zneg_pos
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_pos"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_pos
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_pos: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_pos"
  let s ← getConstInfo ``ZNum.zneg_neg
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_neg"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_neg
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_neg: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_neg"
  let s ← getConstInfo ``ZNum.zneg_zneg
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_zneg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_zneg"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_zneg
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_zneg: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_zneg"
  let s ← getConstInfo ``ZNum.zneg_bit1
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_bit1
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_bit1"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_bit1
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_bit1: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_bit1"
  let s ← getConstInfo ``ZNum.zneg_bitm1
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_bitm1
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_bitm1"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_bitm1
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_bitm1: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_bitm1"
  let s ← getConstInfo ``ZNum.zneg_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_succ
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_succ: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_succ"
  let s ← getConstInfo ``ZNum.zneg_pred
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_pred
  unless ← isDefEq s.type t.type do throwError "Type mismatch: ZNum.zneg_pred"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_znum_zneg_pred
  unless ax.isEmpty do throwError "Axioms in ZNum.zneg_pred: {ax}"
  logInfo "exact zero-axiom: ZNum.zneg_pred"
  let s ← getConstInfo ``Num.toZNum_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_toznum_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.toZNum_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_toznum_succ
  unless ax.isEmpty do throwError "Axioms in Num.toZNum_succ: {ax}"
  logInfo "exact zero-axiom: Num.toZNum_succ"
  let s ← getConstInfo ``Num.toZNumNeg_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_toznumneg_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.toZNumNeg_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_toznumneg_succ
  unless ax.isEmpty do throwError "Axioms in Num.toZNumNeg_succ: {ax}"
  logInfo "exact zero-axiom: Num.toZNumNeg_succ"
  let s ← getConstInfo ``Num.pred_succ
  let t ← getConstInfo ``Peanlib.BinaryNat.zbinary_auto_num_pred_succ
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Num.pred_succ"
  let ax ← collectAxioms ``Peanlib.BinaryNat.zbinary_auto_num_pred_succ
  unless ax.isEmpty do throwError "Axioms in Num.pred_succ: {ax}"
  logInfo "exact zero-axiom: Num.pred_succ"
