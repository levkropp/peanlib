import Mathlib.Data.Int.ModEq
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
  audit ``Int.ModEq.refl
  audit ``Int.ModEq.rfl
  audit ``Int.ModEq.symm
  audit ``Int.ModEq.trans
  audit ``Int.modEq_comm
  audit ``Int.modEq_zero_iff_dvd
  audit ``Dvd.dvd.modEq_zero_int
  audit ``Dvd.dvd.zero_modEq_int
  audit ``Int.modEq_iff_dvd
  audit ``Int.neg_modEq_neg
  audit ``Int.modEq_neg
  audit ``Int.ModEq.of_dvd
  audit ``Int.ModEq.mul_left'
  audit ``Int.ModEq.mul_right'
  audit ``Int.ModEq.add
  audit ``Int.ModEq.add_left
  audit ``Int.ModEq.add_right
  audit ``Int.ModEq.add_left_cancel
  audit ``Int.ModEq.add_left_cancel'
  audit ``Int.ModEq.add_right_cancel
  audit ``Int.ModEq.add_right_cancel'
  audit ``Int.ModEq.neg
  audit ``Int.ModEq.sub
  audit ``Int.ModEq.sub_left
  audit ``Int.ModEq.sub_right
  audit ``Int.ModEq.mul_left
  audit ``Int.ModEq.mul_right
  audit ``Int.ModEq.mul
  audit ``Int.ModEq.of_mul_left
  audit ``Int.ModEq.of_mul_right
  audit ``Int.ModEq.dvd_iff
  audit ``Int.modulus_modEq_zero
  audit ``Int.add_modEq_left_iff
  audit ``Int.add_modEq_right_iff
  audit ``Int.left_modEq_add_iff
  audit ``Int.right_modEq_add_iff
  audit ``Int.add_modulus_modEq_iff
  audit ``Int.modulus_add_modEq_iff
  audit ``Int.modEq_add_modulus_iff
  audit ``Int.modEq_modulus_add_iff
  audit ``Int.add_mul_modulus_modEq_iff
  audit ``Int.mul_modulus_add_modEq_iff
  audit ``Int.modEq_add_mul_modulus_iff
  audit ``Int.modEq_mul_modulus_add_iff
  audit ``Int.add_modulus_mul_modEq_iff
  audit ``Int.modulus_mul_add_modEq_iff
  audit ``Int.modEq_add_modulus_mul_iff
  audit ``Int.modEq_modulus_mul_add_iff
  audit ``Int.sub_modulus_modEq_iff
  audit ``Int.sub_modulus_mul_modEq_iff
  audit ``Int.modEq_sub_modulus_iff
  audit ``Int.modEq_sub_modulus_mul_iff
  audit ``Int.modEq_one
  audit ``Int.modEq_sub
  audit ``Int.modEq_zero_iff
  audit ``Int.modEq_add_fac_self
