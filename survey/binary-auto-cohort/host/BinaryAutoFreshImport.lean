import BinaryAutoPorts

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
