import IntAbsPorts

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_inj_of_nonneg_of_nonneg
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonneg_of_nonneg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_inj_of_nonneg_of_nonneg"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonneg_of_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_inj_of_nonneg_of_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_inj_of_nonneg_of_nonneg"
  let s ← getConstInfo ``Int.natAbs_inj_of_nonpos_of_nonpos
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonpos_of_nonpos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_inj_of_nonpos_of_nonpos"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonpos_of_nonpos
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_inj_of_nonpos_of_nonpos: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_inj_of_nonpos_of_nonpos"
  let s ← getConstInfo ``Int.natAbs_inj_of_nonneg_of_nonpos
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonneg_of_nonpos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_inj_of_nonneg_of_nonpos"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonneg_of_nonpos
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_inj_of_nonneg_of_nonpos: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_inj_of_nonneg_of_nonpos"
  let s ← getConstInfo ``Int.natAbs_inj_of_nonpos_of_nonneg
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonpos_of_nonneg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_inj_of_nonpos_of_nonneg"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_inj_of_nonpos_of_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_inj_of_nonpos_of_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_inj_of_nonpos_of_nonneg"
