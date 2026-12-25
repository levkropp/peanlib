import RulesStock
import Lean
open Lean Elab Command

def baselineNames : List Name := [
  (Name.str Name.anonymous "Eq"),
  (Name.str (Name.str Name.anonymous "Eq") "refl"),
  (Name.str (Name.str Name.anonymous "Eq") "rec"),
  (Name.str Name.anonymous "Bool"),
  (Name.str (Name.str Name.anonymous "Bool") "false"),
  (Name.str (Name.str Name.anonymous "Bool") "true"),
  (Name.str (Name.str Name.anonymous "Bool") "rec"),
  (Name.str Name.anonymous "rfl"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolTrue"),
  (Name.str Name.anonymous "False"),
  (Name.str (Name.str Name.anonymous "False") "rec"),
  (Name.str Name.anonymous "Not"),
  (Name.str Name.anonymous "Decidable"),
  (Name.str (Name.str Name.anonymous "Decidable") "isFalse"),
  (Name.str (Name.str Name.anonymous "Decidable") "isTrue"),
  (Name.str (Name.str Name.anonymous "Decidable") "rec"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideTrue"),
  (Name.str Name.anonymous "Nat"),
  (Name.str (Name.str Name.anonymous "Nat") "zero"),
  (Name.str (Name.str Name.anonymous "Nat") "succ"),
  (Name.str (Name.str Name.anonymous "Nat") "rec"),
  (Name.str Name.anonymous "OfNat"),
  (Name.str (Name.str Name.anonymous "OfNat") "mk"),
  (Name.str (Name.str Name.anonymous "OfNat") "rec"),
  (Name.str (Name.str Name.anonymous "OfNat") "ofNat"),
  (Name.str Name.anonymous "instOfNatNat"),
  (Name.str (Name.str Name.anonymous "StockRules") "natZero"),
  (Name.str (Name.str Name.anonymous "StockRules") "natSucc"),
  (Name.str (Name.str Name.anonymous "Decidable") "casesOn"),
  (Name.str (Name.str Name.anonymous "Decidable") "decide"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideIsTrue"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideIsFalse"),
  (Name.str Name.anonymous "PUnit"),
  (Name.str (Name.str Name.anonymous "PUnit") "unit"),
  (Name.str (Name.str Name.anonymous "PUnit") "rec"),
  (Name.str Name.anonymous "Unit"),
  (Name.str (Name.str Name.anonymous "Bool") "casesOn"),
  (Name.str (Name.str Name.anonymous "Unit") "unit"),
  (Name.str (Name.str (Name.str Name.anonymous "Bool") "and") "match_1"),
  (Name.str (Name.str Name.anonymous "Bool") "and"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolAndFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolAndTrue"),
  (Name.str (Name.str Name.anonymous "cond") "match_1"),
  (Name.str (Name.str Name.anonymous "Bool") "or"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolOrFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "boolOrTrue"),
  (Name.str Name.anonymous "DecidableEq"),
  (Name.str (Name.str (Name.str Name.anonymous "Bool") "decEq") "match_1"),
  (Name.str (Name.str Name.anonymous "Bool") "noConfusionType"),
  (Name.str (Name.str Name.anonymous "Eq") "ndrec"),
  (Name.str (Name.str Name.anonymous "Bool") "noConfusion"),
  (Name.str (Name.str Name.anonymous "Bool") "decEq"),
  (Name.str Name.anonymous "instDecidableEqBool"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideTrueEqTrue"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideFalseEqTrue"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideTrueEqFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "decideFalseEqFalse"),
  (Name.str (Name.str Name.anonymous "StockRules") "ofNatNat"),
  (Name.str Name.anonymous "outParam"),
  (Name.str Name.anonymous "HAdd"),
  (Name.str (Name.str Name.anonymous "HAdd") "mk"),
  (Name.str (Name.str Name.anonymous "HAdd") "rec"),
  (Name.str (Name.str Name.anonymous "HAdd") "hAdd"),
  (Name.str Name.anonymous "Add"),
  (Name.str (Name.str Name.anonymous "Add") "mk"),
  (Name.str (Name.str Name.anonymous "Add") "rec"),
  (Name.str (Name.str Name.anonymous "Add") "add"),
  (Name.str Name.anonymous "instHAdd"),
  (Name.str Name.anonymous "PProd"),
  (Name.str (Name.str Name.anonymous "PProd") "mk"),
  (Name.str (Name.str Name.anonymous "PProd") "rec"),
  (Name.str (Name.str Name.anonymous "Nat") "below"),
  (Name.str (Name.str (Name.str Name.anonymous "Nat") "brecOn") "go"),
  (Name.str (Name.str Name.anonymous "Nat") "brecOn"),
  (Name.str (Name.str Name.anonymous "Nat") "casesOn"),
  (Name.str (Name.str (Name.str Name.anonymous "Nat") "add") "match_1"),
  (Name.str (Name.str (Name.str Name.anonymous "Nat") "add") "_f"),
  (Name.str (Name.str Name.anonymous "Nat") "add"),
  (Name.str Name.anonymous "instAddNat"),
  (Name.str (Name.str Name.anonymous "StockRules") "hAddNat"),
  (Name.str (Name.str Name.anonymous "StockRules") "natAddZero"),
  (Name.str (Name.str Name.anonymous "StockRules") "natAddSucc")]

run_cmd do
  let mut seen : Std.HashSet Name := {}
  for n in baselineNames do
    if seen.contains n then throwError m!"duplicate baseline name {n}"
    seen := seen.insert n
    unless (← getEnv).contains n do throwError m!"missing stock declaration {n}"
    let axs ← Lean.collectAxioms n
    unless axs.isEmpty do throwError m!"baseline declaration {n} has axioms {axs}"
    let ci ← getConstInfo n
    match ci with
    | .axiomInfo _ | .quotInfo _ | .opaqueInfo _ => throwError m!"forbidden baseline kind {n}"
    | _ => pure ()
  logInfo m!"STOCK_RULESSTOCK_ALL_ZERO_AXIOMS {seen.size}/{baselineNames.length}"
set_option pp.all true in
#check @StockRules.boolFalse
#print axioms StockRules.boolFalse
