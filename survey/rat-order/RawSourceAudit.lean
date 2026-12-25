import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.NNRat.Defs
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.lt_iff_le_not_ge", ``Rat.lt_iff_le_not_ge),
    ("Rat.num_neg", ``Rat.num_neg),
    ("Rat.num_nonpos", ``Rat.num_nonpos),
    ("Rat.num_pos", ``Rat.num_pos),
    ("NNRat.num_pos", ``NNRat.num_pos),
    ("Rat.num_lt_denom_iff", ``Rat.num_lt_denom_iff),
    ("Rat.num_le_denom_iff", ``Rat.num_le_denom_iff),
    ("NNRat.lt_def", ``NNRat.lt_def),
    ("NNRat.coe_lt_coe", ``NNRat.coe_lt_coe),
    ("NNRat.le_def", ``NNRat.le_def),
    ("NNRat.coe_le_coe", ``NNRat.coe_le_coe),
    ("NNRat.coe_mono", ``NNRat.coe_mono),
    ("NNRat.coe_nonneg", ``NNRat.coe_nonneg),
    ("NNRat.nonpos_iff_eq_zero", ``NNRat.nonpos_iff_eq_zero)]
  let mut cache : NameMap (Array Name) := {}
  for (label,name) in rows do
    let some (.thmInfo t) := (← getEnv).find? name | throwError "not a theorem: {name}"
    let mut found : Array String := #[]
    for c in t.type.getUsedConstants do
      let deps ← match cache.find? c with
        | some deps => pure deps
        | none => collectAxioms c
      cache := cache.insert c deps
      for a in deps do
        unless found.contains a.toString do found := found.push a.toString
    IO.println ((toJson (label,found)).compress)
