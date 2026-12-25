import Mathlib.Data.BitVec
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
  audit ``BitVec.ofFin_intCast
  audit ``BitVec.toFin_intCast
  audit ``BitVec.toNat_injective
  audit ``BitVec.toFin_injective
  audit ``BitVec.toFin_nsmul
  audit ``BitVec.toFin_zsmul
  audit ``BitVec.toFin_pow
#print axioms BitVec.ofInt
#print axioms BitVec.toFin
#print axioms BitVec.ofFin
#print axioms BitVec.toNat
#print axioms BitVec.instCommRing
#print BitVec.toFin_intCast
#print BitVec.toFin_nsmul
#print BitVec.toFin_zsmul
#print BitVec.toFin_pow
