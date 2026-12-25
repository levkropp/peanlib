import ENatPowSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ENat.epow_def,`ENat.epow_right_mono,`ENat.one_le_epow,`ENat.epow_pos,`ENat.epow_left_mono,`ENat.epow_eq_zero_iff,`ENat.epow_eq_one_iff,`ENat.epow_add,`ENat.mul_epow,`ENat.epow_mul] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
set_option pp.all true in
#check @ENat.epow_def
#print axioms Peanlib.ENatPow.ePowEqZero
#print axioms Peanlib.ENatPow.ePowEqOne
#print axioms Peanlib.ENatPow.ePowLeftMono
#print axioms Peanlib.ENatPow.ePowRightMono
#print axioms Peanlib.ENatPow.eAddPow
#print axioms Peanlib.ENatPow.eMulPow
#print axioms Peanlib.ENatPow.ePowMul
