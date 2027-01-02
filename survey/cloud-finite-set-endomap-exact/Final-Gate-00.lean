import SetEndomapPort
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def exactDependencyClosure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then exactDependencyClosure env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      exactDependencyClosure env (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Set.Finite.surjOn_iff_bijOn_of_mapsTo
  let proof := `Peanlib.CloudFiniteSetEndomap.surjOnIffBij
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`Set.Finite.surjOn_iff_bijOn_of_mapsTo, `Set.Finite.injOn_iff_bijOn_of_mapsTo, `Finite.injective_iff_surjective, `Finite.surjective_of_injective] do
    if closure.contains forbidden then throwError "opaque-inclusive original source proof used"
  for n in [`Replay.verified,`Replay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  IO.println (toJson rawDeps).compress
  unless rawDeps.isEmpty do throwError "raw source type acquired dependencies"
  addDecl (.thmDecl {name := `Peanlib.CloudFiniteSetEndomap.surjOnIffBijFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudFiniteSetEndomap.surjOnIffBijFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
#print axioms Peanlib.CloudFiniteSetEndomap.surjOnIffBij
#print axioms Peanlib.CloudFiniteSetEndomap.surjOnIffBijFreshRaw
