import IntUnitSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.isUnit_iff_abs_eq,`Int.isUnit_sq,`Int.units_sq,`Int.units_pow_two,`Int.units_mul_self,`Int.units_inv_eq_self,`Int.units_div_eq_mul,`Int.units_coe_mul_self,`Int.units_pow_eq_pow_mod_two,`Int.natAbs_eq_iff_associated,`Int.neg_one_pow_ne_zero,`Int.sq_eq_one_of_sq_lt_four,`Int.sq_eq_one_of_sq_le_three] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
