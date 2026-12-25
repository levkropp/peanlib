import IntPorts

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
