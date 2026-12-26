import StrongId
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
        | some c => c.type.getUsedConstants.toList ++ (c.value? (allowOpaque := true) |>.map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.IsStrongDvdSequence.id
  let proof := `Peanlib.StrongDvdIdentity.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if sourceOccurs env source [proof] then throwError "original proof occurs transitively"
  for n in [`Replay.exportedNegative,`Peanlib.StrongDvdSequencePA.laws] do
    unless sourceOccurs env n [proof] do throwError "checked arithmetic lineage missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"
  unless rawDeps.isEmpty do throwError "direct source unexpectedly has type axioms"
  addDecl (.thmDecl {name := `Peanlib.StrongDvdIdentity.checkedRaw,levelParams := raw.levelParams,type := raw.type,value := mkConst proof})
  unless (← collectAxioms `Peanlib.StrongDvdIdentity.checkedRaw).isEmpty do throwError "raw exact assignment has axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.StrongDvdIdentity.exact
#print axioms Peanlib.StrongDvdIdentity.checkedRaw
