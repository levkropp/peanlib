import Mathlib.Data.NNRat.Defs
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("NNRat.divNat_inj", ``NNRat.divNat_inj),
    ("NNRat.num_divNat_den", ``NNRat.num_divNat_den),
    ("NNRat.natCast_eq_divNat", ``NNRat.natCast_eq_divNat),
    ("NNRat.divNat_mul_left", ``NNRat.divNat_mul_left),
    ("NNRat.divNat_mul_right", ``NNRat.divNat_mul_right),
    ("NNRat.divNat_zero", ``NNRat.divNat_zero)]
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
