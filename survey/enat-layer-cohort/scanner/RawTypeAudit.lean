import ENatLayerSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ENat.natCast_lift,`ENat.lift_lt_iff,`ENat.lift_le_iff,`ENat.lt_lift_iff,`ENat.le_lift_iff,`ENat.lift_zero,`ENat.lift_one,`ENat.lift_ofNat,`ENat.lift_add,`ENat.lift_eq_toNat_of_lt_top,`ENat.toNat_eq_iff_eq_natCast,`ENat.toNat_ofNat,`ENat.succ_natCast,`ENat.succ_top,`ENat.succ_def,`ENat.WithBot.eq_top_iff_forall_ge,`ENat.WithBot.lt_add_one_iff,`ENat.WithBot.add_one_le_iff,`ENat.WithBot.add_one_le_natCast_iff,`ENat.WithBot.add_one_le_zero_iff,`ENat.WithBot.add_natCast_cancel,`ENat.WithBot.add_one_cancel,`ENat.WithBot.add_ofNat_cancel,`ENat.WithBot.natCast_add_cancel,`ENat.WithBot.one_add_cancel,`ENat.WithBot.ofNat_add_cancel,`ENat.WithBot.add_le_add_natCast_right_iff,`ENat.WithBot.add_le_add_one_right_iff,`ENat.WithBot.add_le_add_natCast_left_iff,`ENat.WithBot.add_le_add_one_left_iff,`ENat.add_one_natCast_le_withTop_of_lt,`ENat.add_one_eq_coe_top_iff,`ENat.natCast_ne_coe_top,`ENat.one_le_iff_ne_zero_withTop,`ENat.natCast_le_of_coe_top_le_withTop,`ENat.natCast_lt_of_coe_top_le_withTop] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
#check @ENat.lift_lt_iff
#check @ENat.lift_le_iff
#check @ENat.lt_lift_iff
#check @ENat.le_lift_iff
#check @ENat.WithBot.lt_add_one_iff
#check @ENat.WithBot.add_one_le_iff
#check @ENat.WithBot.add_one_le_natCast_iff
#check @ENat.add_one_natCast_le_withTop_of_lt
#check @ENat.natCast_le_of_coe_top_le_withTop
