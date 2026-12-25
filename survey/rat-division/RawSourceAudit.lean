import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.div_def'", ``Rat.div_def'),
    ("Rat.intCast_div_eq_divInt", ``Rat.intCast_div_eq_divInt),
    ("Rat.natCast_div_eq_divInt", ``Rat.natCast_div_eq_divInt),
    ("Rat.num_div_eq_of_coprime", ``Rat.num_div_eq_of_coprime),
    ("Rat.den_div_eq_of_coprime", ``Rat.den_div_eq_of_coprime),
    ("Rat.div_int_inj", ``Rat.div_int_inj),
    ("Rat.exists_eq_mul_div_num_and_eq_mul_div_den", ``Rat.exists_eq_mul_div_num_and_eq_mul_div_den),
    ("Rat.den_div_intCast_eq_one_iff", ``Rat.den_div_intCast_eq_one_iff),
    ("Rat.den_div_natCast_eq_one_iff", ``Rat.den_div_natCast_eq_one_iff)]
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
