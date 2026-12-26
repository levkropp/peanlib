import {readFileSync,writeFileSync,copyFileSync,mkdirSync,existsSync,readdirSync} from 'node:fs'
import {join,resolve,delimiter} from 'node:path'
import {sha,run,pretty,read,here,json} from '../tools/environment.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const stage=resolve(process.argv[2]),base=join(stage,'scope_multinomial_closed_cons_bundle'),dir=join(stage,'semantic')
mkdirSync(dir,{recursive:true});for(const n of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(base,n)))copyFileSync(join(base,n),join(dir,n))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:dir,env})
const host='import Mathlib.Data.Nat.Choose.Multinomial\nimport Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Data.Nat.Factorization.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopeFactorialRange.lean.inc')+'\n'+read('survey/ScopeMultinomialDigitDecrease.lean.inc')+'\n'+read('survey/ScopeNatBitwise.lean.inc')+'\n'+read('survey/ScopeMultinomialRead.lean.inc')+'\n'+read('survey/ScopeMultinomialList.lean.inc')+'\n'+read('survey/ScopeMultinomialMultiset.lean.inc')+'\n'+read('survey/ScopeMultinomialCodedSemantic.lean.inc')
writeFileSync(join(dir,'MultinomialSemantic.lean'),host)
lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
const validation=lean(['--root=.','-o','MultinomialSemantic.olean','MultinomialSemantic.lean'],env)
console.log(validation)

const fresh=String.raw`import MultinomialSemantic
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
  let src := \`Multiset.multinomial_cons
  let eqName := \`Peanlib.ScopeListSum.closedSemanticEquivalence
  let target := \`Peanlib.ScopeListSum.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst \`Peanlib.ScopeListSum.RawMultiCons) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst \`\`Iff) raw.type (mkConst \`Peanlib.ScopeListSum.ClosedMultiCons)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE \`checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  if sourceOccurs env src eq.value.getUsedConstants.toList then throwError "source proof occurs transitively"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
#print axioms Peanlib.ScopeListSum.closedSemanticEquivalence
#print axioms Peanlib.ScopeListSum.codedTarget
#print axioms Peanlib.ScopeListSum.rawToCoded
#print axioms Peanlib.ScopeListSum.codedToRaw
`.replaceAll('\\`','`')
writeFileSync(join(dir,'FreshSemantic.lean'),fresh)
const freshLog=lean(['FreshSemantic.lean'],env)
console.log(freshLog)
const [rawDeps,[eqDeps,codedDeps]]=JSON.parse(freshLog.split('\n')[0]);assert.deepEqual(codedDeps,[])
const dest=here('survey','finite-data','multinomial-multiset-closed-cons-semantic');mkdirSync(dest,{recursive:true})
for(const n of ['task.json','proof.json','Replay.lean','evidence.json','MultinomialSemantic.lean','FreshSemantic.lean'])copyFileSync(join(dir,n),join(dest,n))
const rawAudit="import Mathlib.Data.Nat.Choose.Multinomial\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\n#check @Multiset.multinomial_cons\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? `Multiset.multinomial_cons | throwError \"raw original source missing\"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n  unless rawDeps == #[\"propext\",\"Classical.choice\",\"Quot.sound\"] do throwError \"unexpected original raw type dependency\"\n  IO.println (toJson rawDeps).compress\n"
const stockScript="param([Parameter(Mandatory=$true)][string]$MathlibWorkspace)\n$ErrorActionPreference = 'Stop'\nSet-Location $PSScriptRoot\n$mathlib=Join-Path $MathlibWorkspace '.lake/packages/mathlib'\n$pin=(git -C $mathlib rev-parse HEAD).Trim()\nif($LASTEXITCODE -ne 0 -or $pin -ne '0df444a360eaa60ab8c11dca51a86af692955474'){throw \"Wrong Mathlib revision: $pin\"}\n$lean=(lean --version)\nif($LASTEXITCODE -ne 0 -or $lean -notmatch '4\\.33\\.1'){throw \"Wrong stock Lean version: $lean\"}\n$meta=Get-Content -Raw semantic-evidence.json|ConvertFrom-Json\nforeach($p in $meta.file_sha256.PSObject.Properties){\n  $hash=(Get-FileHash -LiteralPath (Join-Path $PSScriptRoot $p.Name) -Algorithm SHA256).Hash.ToLowerInvariant()\n  if($hash -ne $p.Value){throw \"Hash mismatch: $($p.Name)\"}\n}\n$paths=((Get-ChildItem (Join-Path $MathlibWorkspace '.lake/packages') -Directory|%{Join-Path $_.FullName '.lake/build/lib/lean'}|?{Test-Path $_}) -join [IO.Path]::PathSeparator)\n$env:LEAN_PATH=''\n$env:LEAN_SRC_PATH=''\nlean --root=. -o Replay.olean Replay.lean\nif($LASTEXITCODE -ne 0){throw 'Standalone PA replay rejected'}\n$env:LEAN_PATH=$PSScriptRoot+[IO.Path]::PathSeparator+$paths\nlean RawTypeAudit.lean\nif($LASTEXITCODE -ne 0){throw 'Raw original source audit failed'}\nforeach($module in @('MultinomialSemantic')){\n  lean --root=. -o \"$module.olean\" \"$module.lean\"\n  if($LASTEXITCODE -ne 0){throw \"Host module rejected: $module\"}\n}\nlean FreshSemantic.lean\nif($LASTEXITCODE -ne 0){throw 'Fresh raw semantic equivalence rejected'}\n\n"
writeFileSync(join(dest,'RawTypeAudit.lean'),rawAudit);writeFileSync(join(dir,'RawTypeAudit.lean'),rawAudit);writeFileSync(join(dest,'verify-stock.ps1'),stockScript)
const rawLog=lean(['RawTypeAudit.lean'],mathlib);assert.ok(rawLog.includes('Multiset.multinomial_cons :'));assert.deepEqual(JSON.parse(rawLog.trim().split('\n').at(-1)),rawDeps)
const validationLog=rawLog+validation+freshLog;writeFileSync(join(dest,'validation.log'),validationLog)
const rec=JSON.parse(readFileSync(join(dest,'evidence.json'),'utf8')),task=JSON.parse(readFileSync(join(dest,'task.json'),'utf8')),catalog=json('sources/scope-evidence.json')
const readme="# Multiset multinomial cons: first-order semantic representation\n\nSemantic equivalence only, not an exact source match. The PA bundle proves the actual closed-form coded coefficient cons identity. Input, sum, product, and recursive multinomial beta traces are explicit natural-number codes. The coded coefficient on each prefix is factorial(sum) divided by product of factorials; the PA balance invariant and quotient uniqueness give the cons law. The host proves raw original Multiset proposition ↔ this precise universally quantified coded theorem in both directions. Arbitrary quotient representatives are eliminated constructively and input/trace table encodings are built by the PA beta-append law. The raw theorem itself is not used transitively. Host quotient interpretation axioms are recorded; coded PA target has no axioms.\n"
writeFileSync(join(dest,'README.md'),readme)
writeFileSync(join(dest,'semantic-evidence.json'),pretty({tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source:'Multiset.multinomial_cons',sourceModule:'Mathlib.Data.Nat.Choose.Multinomial',mathlibRevision:catalog.mathlibRevision,leanVersion:catalog.leanVersion,paTaskId:rec.id,paSha256:rec.sha256,paZeroAxiomDeclarations:rec.zeroAxiomDeclarations,paWholeFormula:task[1],codedTargetProjection:'Peanlib.ScopeListSum.codedTarget',rawTypeExactKernelChecked:true,rawTypeAxioms:rawDeps,semanticEquivalence:'Peanlib.ScopeListSum.closedSemanticEquivalence',semanticEquivalenceAxioms:eqDeps,rawToCoded:'Peanlib.ScopeListSum.rawToCoded',codedToRaw:'Peanlib.ScopeListSum.codedToRaw',sourceProofOccursTransitively:false,codedTargetAxioms:codedDeps,file_sha256:Object.fromEntries(readdirSync(dest).filter(n=>n!=='semantic-evidence.json').map(n=>[n,sha(readFileSync(join(dest,n)))])),validationLogPath:'validation.log',validationLogSha256:sha(validationLog),freshRawTypeAudit:rawLog.trim(),freshTypedAssignmentAccepted:true}))
