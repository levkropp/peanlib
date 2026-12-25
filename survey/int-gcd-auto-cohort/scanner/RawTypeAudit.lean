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
  audit ``Int.gcd_emod
  audit ``Int.gcd_def
  audit ``Int.lcm_def
  audit ``Int.gcd_eq_one_of_gcd_mul_right_eq_one_left
  audit ``Int.gcd_eq_one_of_gcd_mul_right_eq_one_right
  audit ``Int.ne_zero_of_gcd
  audit ``Int.dvd_of_dvd_mul_left_of_gcd_one
  audit ``Int.dvd_of_dvd_mul_right_of_gcd_one
  audit ``Int.gcd_ofNat_negSucc
  audit ``Int.gcd_negSucc_ofNat
  audit ``Int.gcd_negSucc_negSucc
  audit ``Int.gcd_right_comm
  audit ``Int.ModEq.cancel_right_div_gcd
  audit ``Int.ModEq.cancel_left_div_gcd
  audit ``Int.modEq_and_modEq_iff_modEq_lcm
