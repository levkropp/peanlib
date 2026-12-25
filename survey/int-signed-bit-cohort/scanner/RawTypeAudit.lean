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
  audit ``Int.bodd_zero
  audit ``Int.bodd_one
  audit ``Int.bodd_two
  audit ``Int.bodd_coe
  audit ``Int.bodd_subNatNat
  audit ``Int.bodd_negOfNat
  audit ``Int.bodd_neg
  audit ``Int.bodd_add
  audit ``Int.bodd_mul
  audit ``Int.bodd_add_div2
  audit ``Int.div2_val
  audit ``Int.bit_val
  audit ``Int.bit_decomp
  audit ``Int.bit_zero
  audit ``Int.bit_coe_nat
  audit ``Int.bit_negSucc
  audit ``Int.bodd_bit
  audit ``Int.testBit_bit_zero
  audit ``Int.testBit_bit_succ
  audit ``Int.div2_bit
  audit ``Int.lnot_bit
  audit ``Int.testBit_lnot
