import QuadSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Zsqrtd.nsmul_val,`Zsqrtd.smul_val,`Zsqrtd.muld_val,`Zsqrtd.dmuld,`Zsqrtd.smuld_val,`Zsqrtd.decompose,`Zsqrtd.re_smul,`Zsqrtd.im_smul,`Zsqrtd.intCast_val,`Zsqrtd.ofInt_eq_intCast,`Zsqrtd.natCast_val] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
