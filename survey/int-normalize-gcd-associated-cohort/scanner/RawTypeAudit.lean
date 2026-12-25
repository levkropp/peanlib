import IntNormalizeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.normUnit_eq,`Int.normalize_of_nonneg,`Int.normalize_of_nonpos,`Int.normalize_coe_nat,`Int.abs_eq_normalize,`Int.nonneg_of_normalize_eq_self,`Int.nonneg_iff_normalize_eq_self,`Int.eq_of_associated_of_nonneg,`Int.exists_unit_of_abs,`Int.associated_natAbs,`Int.associated_iff_natAbs,`Int.associated_iff,`Int.coe_gcd,`Int.coe_lcm,`Int.natAbs_gcd,`Int.natAbs_lcm,`Int.gcd_nonneg,`Int.lcm_nonneg,`Int.gcd_eq_natAbs] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
