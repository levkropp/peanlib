import QuadSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Zsqrtd.norm_eq_mul_conj,`Zsqrtd.norm_neg,`Zsqrtd.norm_conj,`Zsqrtd.norm_zero,`Zsqrtd.norm_one,`Zsqrtd.norm_intCast,`Zsqrtd.norm_natCast,`Zsqrtd.mul_star] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
