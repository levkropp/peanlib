import SignedBitSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:={}) : Bool :=
  match todo with
  | []=>false
  | n::rest=>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next:=match env.find? n with
        | none=>[]
        | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Int.bitwise_diff
  let eqName := `Peanlib.SignedBitSemantic.semanticDiff
  let target := `Peanlib.SignedBitSemantic.codedDiff
  let some (.thmInfo raw) := env.find? src | throwError "original source missing"
  let some (.thmInfo equiv) := env.find? eqName | throwError "equivalence missing"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.SignedBitSemantic.RawDiff) | throwError "complete raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.SignedBitSemantic.CodedDiff)
  let .ok true := Kernel.isDefEq env {} equiv.type equivType | throwError "whole raw equivalence discrepancy"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw full typed assignment rejected"
  if sourceOccurs env src [eqName,target,`Peanlib.SignedBitSemantic.rawDiffToCoded,`Peanlib.SignedBitSemantic.codedDiffToRaw] then throwError "source proof occurs transitively"
  for p in [`Peanlib.SignedBitFormal.exportedNegative,`Peanlib.SignedBitFormal.fullDerivation,`Replay.paProof,`SignedNatBitsLinked.paProof] do
    unless sourceOccurs env p [target] do throwError "actual complete PA derivation missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps == #["propext"] do throwError "unexpected original raw dependencies"
  unless eqDeps.size==2 && eqDeps.contains "propext" && eqDeps.contains "Quot.sound" do throwError "unexpected host extensionality axioms"
  unless codedDeps.isEmpty do throwError "coded PA theorem has axioms"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.SignedBitSemantic.semanticDiff
#print axioms Peanlib.SignedBitSemantic.codedDiff
#print axioms Peanlib.SignedBitSemantic.rawDiffToCoded
#print axioms Peanlib.SignedBitSemantic.codedDiffToRaw
