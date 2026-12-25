import NormNonposSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Zsqrtd.norm_nonneg,`Zsqrtd.abs_norm,`Zsqrtd.norm_eq_zero_iff] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
