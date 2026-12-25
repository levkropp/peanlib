import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity

import Lean.Util.CollectAxioms
open Lean Elab Command
private def audit (n : Name) : CommandElabM Unit := do
  let raw ← getConstInfo n
  let mut deps := #[]
  for c in raw.type.getUsedConstants do
    for a in ← collectAxioms c do
      unless deps.contains a do deps := deps.push a
  logInfo m!"RAW_TYPE {n}: {deps}"
run_cmd do
  audit ``Int.abs_eq_natAbs
  audit ``Int.natCast_natAbs
  audit ``Int.sign_mul_abs
  audit ``Int.sign_mul_self_eq_abs
  audit ``Int.abs_natCast
  audit ``Int.natAbs_sub_pos_iff
  audit ``Int.natAbs_sub_ne_zero_iff
  audit ``Int.abs_lt_one_iff
  audit ``Int.abs_le_one_iff
  audit ``Int.one_le_abs
  audit ``Int.eq_zero_of_abs_lt_dvd
  audit ``Int.abs_sub_lt_of_lt_lt
  audit ``Int.ediv_eq_zero_of_lt_abs
  audit ``Int.emod_abs
  audit ``Int.emod_lt_abs
  audit ``Int.abs_ediv_le_abs
  audit ``Int.abs_sign_of_ne_zero
  audit ``Int.sign_eq_ediv_abs'
  audit ``Int.sign_eq_abs_ediv
  audit ``Int.le_abs_of_dvd
  audit ``Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs
  audit ``Int.natAbs_le_of_dvd_ne_zero
  audit ``Int.sign_mul_self_eq_natAbs
  audit ``Int.sign_add_eq_of_sign_eq
  audit ``Int.toNat_pred_coe_of_pos
  audit ``Int.toNat_lt_of_ne_zero
  audit ``Int.natAbs_inj_of_nonneg_of_nonneg
  audit ``Int.natAbs_inj_of_nonpos_of_nonpos
  audit ``Int.natAbs_inj_of_nonneg_of_nonpos
  audit ``Int.natAbs_inj_of_nonpos_of_nonneg
  audit ``Int.natAbs_coe_sub_coe_le_of_le
  audit ``Int.natAbs_coe_sub_coe_lt_of_lt
  audit ``Int.ediv_emod_unique''
  audit ``Int.abs_modEq_two
  audit ``Int.modEq_abs
  audit ``Int.modEq_natAbs
  audit ``Int.natAbs_natCast_sub_natCast_of_ge
  audit ``Int.natAbs_natCast_sub_natCast_of_le
  audit ``Int.natAbs_eq_iff_mul_self_eq
  audit ``Int.natAbs_lt_iff_mul_self_lt
  audit ``Int.natAbs_le_iff_mul_self_le
