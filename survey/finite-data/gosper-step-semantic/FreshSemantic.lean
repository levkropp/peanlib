import GosperSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_trick")
  let eqName := `Peanlib.ScopeListSum.stepEquivalent
  let target := `Peanlib.ScopeListSum.codedStep
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.ScopeListSum.RawGosperLaw) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.ScopeListSum.GosperLaw)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src eq.value.getUsedConstants.toList then throwError "source proof occurs transitively"

  if sourceOccurs env (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_catalan_sub_eq_central_binom_div") eq.value.getUsedConstants.toList then throwError "adjacent Gosper source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.ScopeListSum.stepEquivalent
#print axioms Peanlib.ScopeListSum.codedStep
#print axioms Peanlib.ScopeListSum.rawStepToCoded
#print axioms Peanlib.ScopeListSum.codedStepToRaw
