import fs from 'node:fs';
const base='.work/int-bitwise-sem141/composed/';
const ops=['Or','And','Diff','Xor'],q='`';
for(const cap of ops){
 const mode=cap.toLowerCase(),dir=base+'gates/'+mode+'/',src='Int.bitwise_'+mode,ns='Peanlib.SignedBitSemantic.',eq=ns+'semantic'+cap,target=ns+'coded'+cap,raw=ns+'Raw'+cap,coded=ns+'Coded'+cap,rt=ns+'raw'+cap+'ToCoded',cr=ns+'coded'+cap+'ToRaw';
 fs.mkdirSync(dir,{recursive:true});
 const fresh=`import SignedBitSemantic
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
  let src := ${q}${src}
  let eqName := ${q}${eq}
  let target := ${q}${target}
  let some (.thmInfo raw) := env.find? src | throwError "original source missing"
  let some (.thmInfo equiv) := env.find? eqName | throwError "equivalence missing"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst ${q}${raw}) | throwError "complete raw type mismatch"
  let equivType := mkApp2 (mkConst ${q}${q}Iff) raw.type (mkConst ${q}${coded})
  let .ok true := Kernel.isDefEq env {} equiv.type equivType | throwError "whole raw equivalence discrepancy"
  let .ok _ := Kernel.check env {} (Expr.letE ${q}checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw full typed assignment rejected"
  if sourceOccurs env src [eqName,target,${q}${rt},${q}${cr}] then throwError "source proof occurs transitively"
  for p in [${q}Peanlib.SignedBitFormal.exportedNegative,${q}Peanlib.SignedBitFormal.fullDerivation,${q}Replay.paProof,${q}SignedNatBitsLinked.paProof] do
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
#print axioms ${eq}
#print axioms ${target}
#print axioms ${rt}
#print axioms ${cr}
`;
 const rawAudit=`import Mathlib.Data.Int.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @${src}
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? ${q}${src} | throwError "actual original missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  unless rawDeps==#["propext"] do throwError "raw original type dependencies changed"
  let args:=raw.type.getAppArgs
  let .ok false := Kernel.isDefEq env {} args[1]! args[2]! | throwError "function equality unexpectedly defeq"
  IO.println (toJson rawDeps).compress
  IO.println "original functions are not kernel definitionally equal; no exact credit"
`;
 fs.writeFileSync(dir+'FreshSemantic.lean',fresh);fs.writeFileSync(dir+'RawTypeAudit.lean',rawAudit)
}
