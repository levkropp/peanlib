import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
    ("Rat.mkRat_pos_iff", ``Rat.mkRat_pos_iff),
    ("Rat.mkRat_neg_iff", ``Rat.mkRat_neg_iff),
    ("Rat.mkRat_pos", ``Rat.mkRat_pos),
    ("Rat.mkRat_neg", ``Rat.mkRat_neg),
    ("Rat.mkRat_nonneg_iff", ``Rat.mkRat_nonneg_iff),
    ("Rat.mkRat_nonpos_iff", ``Rat.mkRat_nonpos_iff),
    ("Rat.mkRat_nonneg", ``Rat.mkRat_nonneg),
    ("Rat.mkRat_nonpos", ``Rat.mkRat_nonpos),
    ("Rat.divInt_eq_zero", ``Rat.divInt_eq_zero),
    ("Rat.divInt_ne_zero", ``Rat.divInt_ne_zero),
    ("Rat.mk_num_ne_zero_of_ne_zero", ``Rat.mk_num_ne_zero_of_ne_zero),
    ("Rat.divInt_ne_zero_of_ne_zero", ``Rat.divInt_ne_zero_of_ne_zero),
    ("Rat.num_dvd", ``Rat.num_dvd),
    ("Rat.den_dvd", ``Rat.den_dvd),
    ("Rat.divInt_one", ``Rat.divInt_one),
    ("Rat.intCast_eq_divInt", ``Rat.intCast_eq_divInt),
    ("Rat.divInt_one_one", ``Rat.divInt_one_one),
    ("Rat.neg_def", ``Rat.neg_def)]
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
