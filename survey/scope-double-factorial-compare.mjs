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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','double-factorial')
const host='import Mathlib.Data.Nat.Factorial.DoubleFactorial\nimport Mathlib.Data.Nat.Factorial.SuperFactorial\nimport Mathlib.Data.Nat.Factorial.BigOperators\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Data.Nat.Factorization.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopeFactorialRange.lean.inc')+'\n'+read('survey/ScopeDoubleFactorial.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
  [
    "pos",
    "Nat.doubleFactorial_pos",
    "∀ n:Nat,0<Nat.doubleFactorial n",
    "∀ n:Nat,0<Nat.doubleFactorial n",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad (Eq.mpr (congrArg (Nat.lt 0) (rawDoubleRangeValue n)) (doublePositive L n))"
  ],
  [
    "addtwo",
    "Nat.doubleFactorial_add_two",
    "∀ n:Nat,Nat.doubleFactorial (n+2)=(n+2)*Nat.doubleFactorial n",
    "∀ n:Nat,Nat.doubleFactorial (n+2)=(n+2)*Nat.doubleFactorial n",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad (rfl)"
  ],
  [
    "addone",
    "Nat.doubleFactorial_add_one",
    "∀ n:Nat,Nat.doubleFactorial (n+1)=(n+1)*Nat.doubleFactorial (n-1)",
    "∀ n:Nat,Nat.doubleFactorial (n+1)=(n+1)*Nat.doubleFactorial (n-1)",
    "\n  intro n\n  cases n with\n  | zero =>\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro facTotal rest\n    apply rest\n    intro powTotal rest\n    apply rest\n    intro evenTotal rest\n    apply rest\n    intro oddTotal rest\n    apply rest\n    intro evenPow rest\n    apply rest\n    intro factOdd rest\n    apply rest\n    intro factEven parity\n    let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n    exact bad rfl\n  | succ n =>\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro facTotal rest\n    apply rest\n    intro powTotal rest\n    apply rest\n    intro evenTotal rest\n    apply rest\n    intro oddTotal rest\n    apply rest\n    intro evenPow rest\n    apply rest\n    intro factOdd rest\n    apply rest\n    intro factEven parity\n    let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n    exact bad rfl"
  ],
  [
    "fact",
    "Nat.factorial_eq_mul_doubleFactorial",
    "∀ n:Nat,Nat.factorial (n+1)=Nat.doubleFactorial (n+1)*Nat.doubleFactorial n",
    "∀ n:Nat,Nat.factorial (n+1)=Nat.doubleFactorial (n+1)*Nat.doubleFactorial n",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad ((rawFacRangeValue _).trans ((doubleFactorialValue L n).trans (congrArg₂ Nat.mul (rawDoubleRangeValue _).symm (rawDoubleRangeValue _).symm)))"
  ],
  [
    "le",
    "Nat.doubleFactorial_le_factorial",
    "∀ n:Nat,Nat.doubleFactorial n≤Nat.factorial n",
    "∀ n:Nat,Nat.doubleFactorial n≤Nat.factorial n",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad (Eq.mpr (congrArg₂ (·≤·) (rawDoubleRangeValue n) (rawFacRangeValue n)) (doubleLeFactorial L n))"
  ],
  [
    "pow",
    "Nat.doubleFactorial_two_mul",
    "∀ n:Nat,Nat.doubleFactorial (2*n)=Nat.pow 2 n*Nat.factorial n",
    "∀ n:Nat,Nat.doubleFactorial (2*n)=Nat.pow 2 n*Nat.factorial n",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad ((rawDoubleRangeValue _).trans ((doubleEvenPowValue L n).trans (congrArg (Nat.pow 2 n*·) (rawFacRangeValue n).symm)))"
  ],
  [
    "even",
    "Nat.doubleFactorial_eq_prod_even",
    "∀ n:Nat,Peanlib.ScopeListSum.doubleRangeNative (2*n)=Peanlib.ScopeListSum.rangeProd (fun i=>2*(i+1)) n",
    "",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad (doubleEvenRangeValue L n)"
  ],
  [
    "odd",
    "Nat.doubleFactorial_eq_prod_odd",
    "∀ n:Nat,Peanlib.ScopeListSum.doubleRangeNative (2*n+1)=Peanlib.ScopeListSum.rangeProd (fun i=>2*(i+1)+1) n",
    "",
    "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro facTotal rest\n  apply rest\n  intro powTotal rest\n  apply rest\n  intro evenTotal rest\n  apply rest\n  intro oddTotal rest\n  apply rest\n  intro evenPow rest\n  apply rest\n  intro factOdd rest\n  apply rest\n  intro factEven parity\n  let L : DoubleFactorLaws := ⟨app,facTotal,powTotal,evenTotal,oddTotal,evenPow,factOdd,factEven,parity⟩\n  exact bad (doubleOddRangeValue L n)"
  ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_double_factorial',f)))copyFileSync(join(stage,'scope_double_factorial',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_double_factorial_'+key,dir=batchDir,sourceName=source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-double-factorial',arithmeticStatement:'PA total even and odd double-factorial finite product beta traces, parity decomposition, even double-factorial power/factorial formula, and both parity factorial split identities via PA induction; clean original double-factorial recursion and finite range projection. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
