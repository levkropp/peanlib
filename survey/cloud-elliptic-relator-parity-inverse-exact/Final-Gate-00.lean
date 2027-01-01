import RelatorParityInversePort
import Lean.Util.CollectAxioms
open Lean Elab Command

partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n = src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next ++ rest) (seen.insert n)

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `IsEllipticNet.atomRel_eq
  let proof := `Peanlib.EDSParityInverse.atomRelEq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  for n in [`IsEllipticNet.atomRel_eq,`IsEllipticNet.atomRel_avg_sub,`IsEllipticNet.atomRel_two_mul,`IsEllipticNet.atomRel_eq,`IsEllipticNet.rel_neg,`IsEllipticNet.rel_eq,`IsEllipticNet.atom_same, `IsEllipticNet.rel_eq, `IsEllipticNet.atomRel_same₁₃, `IsEllipticNet.atomRel_same₁₄, `IsEllipticNet.atomRel_same₂₃, `IsEllipticNet.atomRel_same₂₄, `IsEllipticNet.atomRel_same₃₄] do
    if sourceOccurs env n [proof] then throwError "opaque-inclusive original proof used: {n}"
  for n in [`AtomIndexReplay.arithmetic,`AtomIndexReplay.verified,`HalfReplay.exportedNegative,`HalfReplay.verified,`Replay.arithmetic,`Replay.verified,`MulReplay.arithmetic,`MulReplay.verified] do
    unless sourceOccurs env n [proof] do throwError "actual PA root missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless rawDeps.isEmpty do throwError "raw source unexpectedly has axioms"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  addDecl (.thmDecl {name := `Peanlib.EDSParityInverse.atomRelEqFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.EDSParityInverse.atomRelEqFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.EDSParityInverse.atomRelEq
#print axioms Peanlib.EDSParityInverse.atomRelEqFreshRaw
