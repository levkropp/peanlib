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
  audit ``Int.testBit_bitwise
  audit ``Int.testBit_lor
  audit ``Int.testBit_land
  audit ``Int.testBit_ldiff
  audit ``Int.testBit_lxor
  audit ``Int.testBit_lnot
  audit ``Int.bitwise_bit
  audit ``Int.lor_bit
  audit ``Int.land_bit
  audit ``Int.ldiff_bit
  audit ``Int.lxor_bit
  audit ``Int.lnot_bit
  audit ``Int.bitwise_or
  audit ``Int.bitwise_and
  audit ``Int.bitwise_diff
  audit ``Int.bitwise_xor
