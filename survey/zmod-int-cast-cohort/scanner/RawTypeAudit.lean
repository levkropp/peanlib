import Mathlib.Data.ZMod.Basic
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
  audit ``ZMod.intCast_eq_intCast_iff
  audit ``ZMod.intCast_eq_intCast_iff'
  audit ``ZMod.val_intCast
  audit ``ZMod.intCast_zmod_eq_zero_iff_dvd
  audit ``ZMod.intCast_eq_intCast_iff_dvd_sub
  audit ``ZMod.coe_intCast
  audit ``ZMod.intCast_zmod_cast
  audit ``ZMod.intCast_rightInverse
  audit ``ZMod.intCast_surjective
  audit ``ZMod.intCast_eq_iff
  audit ``ZMod.intCast_mod
  audit ``ZMod.natCast_eq_natCast_iff
  audit ``ZMod.natCast_eq_natCast_iff'
  audit ``ZMod.intCast_cast_add
  audit ``ZMod.intCast_cast_mul
  audit ``ZMod.intCast_cast_sub
  audit ``ZMod.intCast_cast_neg
  audit ``ZMod.val_ne_zero
  audit ``ZMod.val_pos
  audit ``ZMod.intCast_eq_zero_iff_even
  audit ``ZMod.natCast_eq_zero_iff_even
  audit ``ZMod.intCast_eq_one_iff_odd
  audit ``ZMod.natCast_eq_one_iff_odd
  audit ``ZMod.natCast_ne_zero_iff_odd
