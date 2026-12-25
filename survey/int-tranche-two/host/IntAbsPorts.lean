import IntPorts
import Lean.Util.CollectAxioms

namespace Peanlib.SignedEncoding
theorem int_two_natAbs_inj_of_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a.natAbs = b.natAbs ↔ a = b := by
  have hA := natAbs_cast_nonneg_cf ha
  have hB := natAbs_cast_nonneg_cf hb
  constructor
  · intro h
    exact hA.symm.trans ((congrArg Int.ofNat h).trans hB)
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans (h.trans hB.symm))

theorem int_two_natAbs_inj_of_nonpos_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) :
    a.natAbs = b.natAbs ↔ a = b := by
  have hA := natAbs_cast_nonpos_cf ha
  have hB := natAbs_cast_nonpos_cf hb
  constructor
  · intro h
    exact int_tranche_int_neg_eq_neg a b (hA.symm.trans ((congrArg Int.ofNat h).trans hB))
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans ((congrArg (fun z : Int => -z) h).trans hB.symm))

theorem int_two_natAbs_inj_of_nonneg_of_nonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a.natAbs = b.natAbs ↔ a = -b := by
  have hA := natAbs_cast_nonneg_cf ha
  have hB := natAbs_cast_nonpos_cf hb
  constructor
  · intro h
    exact hA.symm.trans ((congrArg Int.ofNat h).trans hB)
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans (h.trans hB.symm))

theorem int_two_natAbs_inj_of_nonpos_of_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a.natAbs = b.natAbs ↔ -a = b := by
  have hA := natAbs_cast_nonpos_cf ha
  have hB := natAbs_cast_nonneg_cf hb
  constructor
  · intro h
    exact hA.symm.trans ((congrArg Int.ofNat h).trans hB)
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans (h.trans hB.symm))

end Peanlib.SignedEncoding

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
