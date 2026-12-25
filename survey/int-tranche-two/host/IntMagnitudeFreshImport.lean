import IntMagnitudePorts

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_eq_iff_sq_eq
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_eq_iff_sq_eq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_eq_iff_sq_eq"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_eq_iff_sq_eq
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_eq_iff_sq_eq: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_eq_iff_sq_eq"
  let s ← getConstInfo ``Int.natAbs_le_iff_sq_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_le_iff_sq_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_le_iff_sq_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_le_iff_sq_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_le_iff_sq_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_le_iff_sq_le"
  let s ← getConstInfo ``Int.natAbs_lt_iff_sq_lt
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_lt_iff_sq_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_lt_iff_sq_lt"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_lt_iff_sq_lt
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_lt_iff_sq_lt: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_lt_iff_sq_lt"
  let s ← getConstInfo ``Int.natAbs_natCast_sub_natCast_of_ge
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_ge
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_natCast_sub_natCast_of_ge"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_ge
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_natCast_sub_natCast_of_ge: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_natCast_sub_natCast_of_ge"
  let s ← getConstInfo ``Int.natAbs_natCast_sub_natCast_of_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_natCast_sub_natCast_of_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_natCast_sub_natCast_of_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_natCast_sub_natCast_of_le"
  let s ← getConstInfo ``Int.natAbs_coe_sub_coe_le_of_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_le_of_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_coe_sub_coe_le_of_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_le_of_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_coe_sub_coe_le_of_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_coe_sub_coe_le_of_le"
  let s ← getConstInfo ``Int.natAbs_coe_sub_coe_lt_of_lt
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_lt_of_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_coe_sub_coe_lt_of_lt"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_lt_of_lt
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_coe_sub_coe_lt_of_lt: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_coe_sub_coe_lt_of_lt"
