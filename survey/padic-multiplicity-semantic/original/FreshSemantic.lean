import MultiplicityNative
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let owner := `padicValNat_def'
  let oldAlias := `padicValNat.maxPowDiv_eq_multiplicity
  unless sourceOccurs env owner [oldAlias] do throwError "actual deprecated oldAlias does not reference owner"
  let target := `Peanlib.PadicMultiplicityBridge.coded
  let eqName := `Peanlib.PadicMultiplicityBridge.fullEquivalence
  let rawTo := `Peanlib.PadicMultiplicityBridge.rawToCoded
  let codedTo := `Peanlib.PadicMultiplicityBridge.verifiedCodedToRaw
  let original := `Peanlib.PadicMultiplicityBridge.original
  let codeType := mkConst `Peanlib.PadicMultiplicityBridge.CodedTarget
  for src in [owner,oldAlias] do
    let some (.thmInfo raw) := env.find? src | throwError "actual original source missing"
    let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.PadicMultiplicityBridge.RawTarget) | throwError "raw original full type mismatch"
    let equivType := mkApp2 (mkConst ``Iff) raw.type codeType
    let rawToType ← mkArrow raw.type codeType
    let codedToType ← mkArrow codeType raw.type
    for (nm,ty) in [(eqName,equivType),(target,codeType),(rawTo,rawToType),(codedTo,codedToType),(original,raw.type)] do
      let some (.thmInfo d) := env.find? nm | throwError "proof unavailable"
      let .ok true := Kernel.isDefEq env {} ty d.type | throwError "fresh whole type mismatch {nm}"
      let .ok _ := Kernel.check env {} (Expr.letE `assignment ty (mkConst nm) (.bvar 0) false) | throwError "fresh typed assignment rejected {nm}"
    for forbidden in #[owner,oldAlias,`padicValNat_def,`padicValNat_eq_emultiplicity_of_ne_one,`padicValNat_eq_emultiplicity,`padicValNat.maxPowDiv_eq_emultiplicity] do
      for d in #[eqName,target,rawTo,codedTo,original] do
        if sourceOccurs env forbidden [d] then throwError "original theorem occurs transitively: {forbidden}"
    for cert in #[`MultReplay.exportedNegative,`MultReplay.verified] do
      unless sourceOccurs env cert [target] do throwError "actual terminal PA certificate missing"
      unless sourceOccurs env cert [original] do throwError "terminal PA certificate not reached from original"
      for d in #[eqName,rawTo,codedTo] do
        if sourceOccurs env cert [d] then throwError "semantic comparator borrows closed PA answer"
    unless sourceOccurs env `Replay.verified [eqName] do throwError "independent power totality PA root not reached"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let eqDeps := (← collectAxioms eqName).map Name.toString
    let rawToDeps := (← collectAxioms rawTo).map Name.toString
    let codedToDeps := (← collectAxioms codedTo).map Name.toString
    let originalDeps := (← collectAxioms original).map Name.toString
    let codedDeps := (← collectAxioms target).map Name.toString
    unless codedDeps.isEmpty do throwError "coded theorem has host axioms"
    for ax in rawDeps ++ eqDeps ++ rawToDeps ++ codedToDeps ++ originalDeps do
      unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unexpected host axiom"
    IO.println (toJson (src.toString,rawDeps,eqDeps,rawToDeps,codedToDeps,originalDeps,codedDeps)).compress
    IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
    IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  for p in #[`MultReplay.paProof,`Replay.paProof] do
    let ax ← collectAxioms p
    unless ax.isEmpty do throwError "PA derivation wrapper has axioms"
  IO.println "Both raw original source types, same actual deprecated oldAlias, iff/directions, full typed assignments, opaque dependency excludes both source proofs; terminal PA and independent power-total PA roots reached."

#print axioms Peanlib.PadicMultiplicityBridge.coded
#print axioms Peanlib.PadicMultiplicityBridge.fullEquivalence
#print axioms Peanlib.PadicMultiplicityBridge.rawToCoded
#print axioms Peanlib.PadicMultiplicityBridge.verifiedCodedToRaw
#print axioms Peanlib.PadicMultiplicityBridge.original
#print axioms MultReplay.paProof

