import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.mul_eq_mkRat", ``Rat.mul_eq_mkRat),
    ("Rat.mul_num", ``Rat.mul_num),
    ("Rat.mul_den", ``Rat.mul_den),
    ("Rat.den_mul_den_eq_den_mul_gcd", ``Rat.den_mul_den_eq_den_mul_gcd),
    ("Rat.num_mul_num_eq_num_mul_gcd", ``Rat.num_mul_num_eq_num_mul_gcd),
    ("Rat.mul_self_num", ``Rat.mul_self_num),
    ("Rat.mul_self_den", ``Rat.mul_self_den),
    ("Rat.mul_num_den'", ``Rat.mul_num_den'),
    ("NNRat.mul_def", ``NNRat.mul_def),
    ("NNRat.mul_num", ``NNRat.mul_num),
    ("NNRat.mul_den", ``NNRat.mul_den),
    ("NNRat.den_mul_den_eq_den_mul_gcd", ``NNRat.den_mul_den_eq_den_mul_gcd),
    ("NNRat.num_mul_num_eq_num_mul_gcd", ``NNRat.num_mul_num_eq_num_mul_gcd)]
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
