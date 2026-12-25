import QuadSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Zsqrtd.re_zero,`Zsqrtd.im_zero,`Zsqrtd.re_one,`Zsqrtd.im_one,`Zsqrtd.re_sqrtd,`Zsqrtd.im_sqrtd,`Zsqrtd.re_ofInt,`Zsqrtd.im_ofInt,`Zsqrtd.re_intCast,`Zsqrtd.im_intCast,`Zsqrtd.re_natCast,`Zsqrtd.im_natCast,`Zsqrtd.re_add,`Zsqrtd.im_add,`Zsqrtd.re_mul,`Zsqrtd.im_mul,`Zsqrtd.re_sub,`Zsqrtd.im_sub,`Zsqrtd.re_neg,`Zsqrtd.re_star,`Zsqrtd.im_neg,`Zsqrtd.im_star,`Zsqrtd.add_def,`Zsqrtd.star_mk,`Zsqrtd.norm_def] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
