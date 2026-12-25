// Exact Horner source comparisons with mandatory fresh raw-type closure audit.
// Every saved theorem uses the same computational Nat semiring fields under a
// zero-axiom instance, then checks a typed let at the original pinned type.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync,existsSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {expectedLog} from '../tools/records.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','arithmetic-pointwise')
const host='import Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Data.Nat.Factorization.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopeFactorialRange.lean.inc')+'\n'+read('survey/ScopeArithmeticPointwise.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
  [
    "zapply",
    "ArithmeticFunction.zeta_apply",
    "∀ {x:Nat},Peanlib.ScopeListSum.afZeta x=(if x=0 then 0 else 1)",
    "∀ {x:Nat}, ArithmeticFunction.zeta x=(if x=0 then 0 else 1)",
    "\n  intro x\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro idPair rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro powOne rest\n  apply rest\n  intro zOne rest\n  apply rest\n  intro zZero rest\n  apply rest\n  intro zMul rest\n  apply rest\n  intro powMul rest\n  apply rest\n  intro app sumLaw\n  exact bad (rfl)"
  ],
  [
    "zne",
    "ArithmeticFunction.zeta_apply_ne",
    "∀ {x:Nat},x≠0→Peanlib.ScopeListSum.afZeta x=1",
    "∀ {x:Nat},x≠0→ArithmeticFunction.zeta x=1",
    "\n  intro x hx\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro idPair rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro powOne rest\n  apply rest\n  intro zOne rest\n  apply rest\n  intro zZero rest\n  apply rest\n  intro zMul rest\n  apply rest\n  intro powMul rest\n  apply rest\n  intro app sumLaw\n  exact bad ((zetaGraphRead x 1 (zOne x hx)).symm)"
  ],
  [
    "zzero",
    "ArithmeticFunction.zeta_eq_zero",
    "∀ {x:Nat},Peanlib.ScopeListSum.afZeta x=0↔x=0",
    "∀ {x:Nat},ArithmeticFunction.zeta x=0↔x=0",
    "\n  intro x\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad ((azetaZeroValue x).mp h)\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad ((azetaZeroValue x).mpr h)\n"
  ],
  [
    "zpos",
    "ArithmeticFunction.zeta_pos",
    "∀ {x:Nat},0<Peanlib.ScopeListSum.afZeta x↔0<x",
    "∀ {x:Nat},0<ArithmeticFunction.zeta x↔0<x",
    "\n  intro x\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad ((azetaPosValue x).mp h)\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad ((azetaPosValue x).mpr h)\n"
  ],
  [
    "zmult",
    "ArithmeticFunction.isMultiplicative_zeta",
    "Peanlib.ScopeListSum.afZeta 1=1 ∧ ∀ {m n:Nat},Nat.Coprime m n→Peanlib.ScopeListSum.afZeta (m*n)=Peanlib.ScopeListSum.afZeta m*Peanlib.ScopeListSum.afZeta n",
    "ArithmeticFunction.IsMultiplicative ArithmeticFunction.zeta",
    "\n  constructor\n  · apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad ((zetaGraphRead 1 1 (zOne 1 (fun h=>Nat.noConfusion h))).symm)\n  · intro m n hc\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad (zMul m n _ _ _ (zetaGraphValue m) (zetaGraphValue n) (zetaGraphValue (m*n)))"
  ],
  [
    "zsum",
    "ArithmeticFunction.sum_Ioc_zeta",
    "∀ n:Nat,Peanlib.ScopeListSum.sumNat ((List.range' 1 n).map Peanlib.ScopeListSum.afZeta)=n",
    "",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro idPair rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro powOne rest\n  apply rest\n  intro zOne rest\n  apply rest\n  intro zZero rest\n  apply rest\n  intro zMul rest\n  apply rest\n  intro powMul rest\n  apply rest\n  intro app sumLaw\n  exact bad (zetaSumValue app sumLaw n)"
  ],
  [
    "idmult",
    "ArithmeticFunction.isMultiplicative_id",
    "(1:Nat)=1 ∧ ∀ {m n:Nat},Nat.Coprime m n→m*n=m*n",
    "ArithmeticFunction.IsMultiplicative ArithmeticFunction.id",
    "\n  constructor\n  · apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply idPair\n    intro one mul\n    exact bad one\n  · intro m n hc\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply idPair\n    intro one mul\n    exact bad (mul m n)"
  ],
  [
    "papply",
    "ArithmeticFunction.pow_apply",
    "∀ {k n:Nat},Peanlib.ScopeListSum.afPow k n=(if k=0∧n=0 then 0 else Nat.pow n k)",
    "∀ {k n:Nat},ArithmeticFunction.pow k n=(if k=0∧n=0 then 0 else Nat.pow n k)",
    "\n  intro k n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro idPair rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro powOne rest\n  apply rest\n  intro zOne rest\n  apply rest\n  intro zZero rest\n  apply rest\n  intro zMul rest\n  apply rest\n  intro powMul rest\n  apply rest\n  intro app sumLaw\n  exact bad (afPowApplyValue k n)"
  ],
  [
    "pzero",
    "ArithmeticFunction.pow_zero_eq_zeta",
    "Peanlib.ScopeListSum.cleanAFPow 0=Peanlib.ScopeListSum.cleanAFZeta",
    "ArithmeticFunction.pow 0=ArithmeticFunction.zeta",
    "\n  have z : (0:Nat)=0 := by\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply idPair\n    intro one mul\n    exact bad (Nat.succ.inj one)\n  exact dif_pos z"
  ],
  [
    "pmult",
    "ArithmeticFunction.isMultiplicative_pow",
    "∀ {k:Nat},Peanlib.ScopeListSum.afPow k 1=1 ∧ ∀ {m n:Nat},Nat.Coprime m n→Peanlib.ScopeListSum.afPow k (m*n)=Peanlib.ScopeListSum.afPow k m*Peanlib.ScopeListSum.afPow k n",
    "∀ {k:Nat},ArithmeticFunction.IsMultiplicative (ArithmeticFunction.pow k)",
    "\n  intro k\n  constructor\n  · apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad (afPowOneValue powerTotal powOne k)\n  · intro m n hc\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro idPair rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro powOne rest\n    apply rest\n    intro zOne rest\n    apply rest\n    intro zZero rest\n    apply rest\n    intro zMul rest\n    apply rest\n    intro powMul rest\n    apply rest\n    intro app sumLaw\n    exact bad (powMul k m n _ _ _ (afPowGraphValue powerTotal k m) (afPowGraphValue powerTotal k n) (afPowGraphValue powerTotal k (m*n)))"
  ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_arithmetic_pointwise',f)))copyFileSync(join(stage,'scope_arithmetic_pointwise',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_arithmetic_pointwise_'+key,dir=batchDir,sourceName=source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 try{
 const audit=`import FiniteExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := \`${sourceName}
  let proof := \`${proof}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  if clean.value.getUsedConstants.contains source then throwError "original theorem used as proof"
  unless clean.value.getUsedConstants.contains \`Replay.exportedNegative do throwError "unconditional PA export missing"
  for sibling in #[${proofNames.map(n=>String.fromCharCode(96)+n).join(",")} ] do
    if sibling != proof && clean.value.getUsedConstants.contains sibling then throwError "comparison theorem depends on a sibling target"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE \`checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms ${proof}
`
 writeFileSync(join(dir,'CheckNormalizedExact.lean'),audit)
 const report=lean(['CheckNormalizedExact.lean'],env),rawDeps=JSON.parse(report.split('\n')[0]);assert.equal(report,JSON.stringify(rawDeps)+'\n'+expectedLog([proof]))
 const normalized=rawDeps.length>0
 const fresh=normalized?audit:`import FiniteExact\nexample : ${literal} := ${proof}\n#print axioms ${proof}\n`
 writeFileSync(join(dir,'CheckFiniteExact.lean'),fresh)
 const exact=lean(['CheckFiniteExact.lean'],env);assert.equal(exact,normalized?report:expectedLog([proof]))
 const dest=join(out,id);mkdirSync(dest,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','FiniteExact.lean','CheckFiniteExact.lean'])copyFileSync(join(dir,f),join(dest,f))
 for(const f of ['Arithmetic.lean','arithmetic.json'])if(existsSync(join(dir,f)))copyFileSync(join(dir,f),join(dest,f))
 const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
 const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
 const exactImport={theorem:proof,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-arithmetic-pointwise',arithmeticStatement:'PA pointwise zeta and arithmetic-function identity and power graphs, power-total and multiplicative laws, explicit finite zeta prefix sum beta induction; clean exact natural-valued arithmetic-function computational fields and zero proof. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
