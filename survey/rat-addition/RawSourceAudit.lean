import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.add_num_den", ``Rat.add_num_den),
    ("Rat.add_num_den'", ``Rat.add_num_den'),
    ("Rat.add_den_dvd_lcm", ``Rat.add_den_dvd_lcm),
    ("Rat.add_den_dvd", ``Rat.add_den_dvd),
    ("Rat.add_intCast_den", ``Rat.add_intCast_den),
    ("Rat.intCast_add_den", ``Rat.intCast_add_den),
    ("Rat.add_natCast_den", ``Rat.add_natCast_den),
    ("Rat.natCast_add_den", ``Rat.natCast_add_den),
    ("Rat.add_ofNat_den", ``Rat.add_ofNat_den),
    ("Rat.ofNat_add_den", ``Rat.ofNat_add_den),
    ("NNRat.add_def", ``NNRat.add_def),
    ("Rat.sub_den_dvd_lcm", ``Rat.sub_den_dvd_lcm),
    ("Rat.sub_den_dvd", ``Rat.sub_den_dvd),
    ("Rat.substr_num_den'", ``Rat.substr_num_den'),
    ("Rat.sub_intCast_den", ``Rat.sub_intCast_den),
    ("Rat.intCast_sub_den", ``Rat.intCast_sub_den),
    ("Rat.sub_natCast_den", ``Rat.sub_natCast_den),
    ("Rat.natCast_sub_den", ``Rat.natCast_sub_den),
    ("Rat.sub_ofNat_den", ``Rat.sub_ofNat_den),
    ("Rat.ofNat_sub_den", ``Rat.ofNat_sub_den)]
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
