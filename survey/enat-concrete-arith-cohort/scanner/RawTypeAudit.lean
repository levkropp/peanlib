import ENatConcreteSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ENat.add_lt_add,`ENat.add_lt_add_of_le_of_lt,`ENat.add_lt_add_of_lt_of_le,`ENat.addLECancellable_of_ne_top,`ENat.addLECancellable_of_lt_top,`ENat.addLECancellable_natCast,`ENat.le_sub_of_add_le_left,`ENat.le_sub_of_add_le_right,`ENat.le_sub_one_of_lt,`ENat.lt_add_left,`ENat.sub_sub_cancel,`ENat.add_left_injective_of_ne_top,`ENat.add_right_injective_of_ne_top,`ENat.mul_right_strictMono,`ENat.mul_left_strictMono,`ENat.mul_le_mul_left_iff,`ENat.mul_le_mul_right_iff,`ENat.mul_le_mul_of_le_right,`ENat.self_le_mul_right,`ENat.self_le_mul_left] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
#check @ENat.add_lt_add
#check @ENat.add_lt_add_of_le_of_lt
#check @ENat.add_lt_add_of_lt_of_le
#check @ENat.le_sub_of_add_le_left
#check @ENat.le_sub_of_add_le_right
#check @ENat.mul_le_mul_left_iff
#check @ENat.mul_le_mul_of_le_right
#check @ENat.self_le_mul_right
#check @ENat.self_le_mul_left
