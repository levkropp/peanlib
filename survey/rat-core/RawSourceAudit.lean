import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.pos", ``Rat.pos),
    ("NNRat.den_pos", ``NNRat.den_pos),
    ("Rat.den_ne_zero", ``Rat.den_ne_zero),
    ("NNRat.den_ne_zero", ``NNRat.den_ne_zero),
    ("Rat.zero_ne_one", ``Rat.zero_ne_one),
    ("Rat.zero_of_num_zero", ``Rat.zero_of_num_zero),
    ("Rat.zero_iff_num_zero", ``Rat.zero_iff_num_zero),
    ("Rat.num_ne_zero", ``Rat.num_ne_zero),
    ("Rat.mk'_zero", ``Rat.mk'_zero),
    ("NNRat.num_ne_zero", ``NNRat.num_ne_zero),
    ("NNRat.coe_eq_zero", ``NNRat.coe_eq_zero),
    ("NNRat.coe_ne_zero", ``NNRat.coe_ne_zero),
    ("Rat.inv_intCast_den", ``Rat.inv_intCast_den),
    ("Rat.inv_natCast_den", ``Rat.inv_natCast_den),
    ("Rat.den_inv_of_ne_zero", ``Rat.den_inv_of_ne_zero),
    ("Rat.inv_natCast_den_of_pos", ``Rat.inv_natCast_den_of_pos),
    ("Rat.den_eq_one_iff", ``Rat.den_eq_one_iff),
    ("Rat.coe_int_num_of_den_eq_one", ``Rat.coe_int_num_of_den_eq_one),
    ("Rat.natCast_eq_one_iff", ``Rat.natCast_eq_one_iff),
    ("Rat.natCast_injective", ``Rat.natCast_injective),
    ("NNRat.ext_num_den", ``NNRat.ext_num_den),
    ("NNRat.ext_num_den_iff", ``NNRat.ext_num_den_iff)]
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
