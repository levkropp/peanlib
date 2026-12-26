import fs from 'node:fs'
const base='.work/nat-choose-semi139/',q='`';
const names={upper:['Upper','upper','Nat.choose_le_pow_div'],strict:['Strict','strict','Nat.choose_lt_pow_div'],lower:['Lower','lower','Nat.pow_le_choose']};
for(const [mode,[cap,lc,src]] of Object.entries(names)){
 const ns='Peanlib.ChooseSemifield.',eq=ns+lc+'Equivalence',target=ns+'coded'+cap,raw=ns+'Raw'+cap,coded=ns+'Coded'+cap,rt=ns+'raw'+cap+'ToCoded',cr=ns+'coded'+cap+'ToRaw';
 const header=`import GraphSemantic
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
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo equiv) := env.find? eqName | throwError "equivalence unavailable"
  let lev := [Level.param ${q}u]
  let rawTy:=raw.type.instantiateLevelParams raw.levelParams lev
  let eqTy:=equiv.type.instantiateLevelParams equiv.levelParams lev
  let .ok true := Kernel.isDefEq env {} rawTy (mkConst ${q}${raw} lev) | throwError "raw type mismatch"
  let equivType:=mkApp2 (mkConst ${q}${q}Iff) rawTy (mkConst ${q}${coded})
  let .ok true := Kernel.isDefEq env {} equivType eqTy | throwError "full raw equivalence mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE ${q}checked equivType (mkConst eqName lev) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src [eqName,target,${q}${rt},${q}${cr}] then throwError "source proof occurs transitively"
  for n in [${q}Replay.exportedNegative,${q}Replay.verified,${q}Replay.paProof] do
    unless sourceOccurs env n [target] do throwError "actual PA root absent"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.all (fun d=>d=="propext"||d=="Quot.sound"||d=="Classical.choice") do throwError "unexpected raw type dependencies"
  unless eqDeps.all (fun d=>d=="propext"||d=="Quot.sound"||d=="Classical.choice") do throwError "unexpected equivalence dependencies"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms ${eq}
#print axioms ${target}
#print axioms ${rt}
#print axioms ${cr}
`;
 const rawAudit=`import Mathlib.Data.Nat.Choose.Bounds
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @${src}
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? ${q}${src} | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
`;
 fs.writeFileSync(base+mode+'/FreshSemantic.lean',header);fs.writeFileSync(base+mode+'/RawTypeAudit.lean',rawAudit)
}
