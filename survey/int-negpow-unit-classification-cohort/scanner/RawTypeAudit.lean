import IntNegPowSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.units_natAbs,`Int.natAbs_of_isUnit,`Int.isUnit_eq_one_or,`Int.isUnit_ne_iff_eq_neg,`Int.isUnit_eq_or_eq_neg,`Int.isUnit_iff,`Int.isUnit_iff_natAbs_eq,`Int.ofNat_isUnit,`Int.isUnit_mul_self,`Int.isUnit_add_isUnit_eq_isUnit_add_isUnit,`Int.units_eq_one_or,`Int.units_ne_iff_eq_neg,`Int.abs_negOnePow,`Int.negOnePow_def,`Int.negOnePow_add,`Int.negOnePow_zero,`Int.negOnePow_one,`Int.negOnePow_succ,`Int.negOnePow_even,`Int.negOnePow_two_mul,`Int.negOnePow_odd,`Int.negOnePow_two_mul_add_one,`Int.negOnePow_eq_one_iff,`Int.negOnePow_eq_neg_one_iff,`Int.negOnePow_neg,`Int.negOnePow_abs,`Int.negOnePow_sub,`Int.negOnePow_eq_iff,`Int.negOnePow_mul_self,`Int.coe_negOnePow_natCast] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
