import ZBinaryAutoPorts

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
