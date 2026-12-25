import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Lemmas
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
  audit ``Int.shiftLeft_neg
  audit ``Int.shiftRight_neg
  audit ``Int.shiftLeft_natCast
  audit ``Int.shiftRight_natCast
  audit ``Int.shiftLeft_negSucc
  audit ``Int.shiftRight_negSucc
  audit ``Int.shiftRight_add'
  audit ``Int.shiftLeft_natCast_right
  audit ``Int.shiftRight_natCast_right
  audit ``Int.shiftLeft_add'
  audit ``Int.shiftLeft_sub
  audit ``Int.shiftLeft_eq_mul_pow
  audit ``Int.one_shiftLeft
  audit ``Int.zero_shiftLeft'
  audit ``Int.zero_shiftRight'
  audit ``Int.div2_val
  audit ``Int.bit_val
  audit ``Int.bit_zero
  audit ``Int.bit_coe_nat
  audit ``Int.bit_negSucc
