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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','totient-primepow-product')
const host='import Mathlib.Data.Nat.Totient\nimport Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')+'\n'+read('survey/ScopePrimeFactorsUnique.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSorted.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSublist.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSubperm.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSquarefree.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopePrimeFactorsCount.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSquarefreeCount.lean.inc')+'\n'+read('survey/ScopePrimeSetProduct.lean.inc')+'\n'+read('survey/ScopePrimeSetPowerProduct.lean.inc')+'\n'+read('survey/ScopePrimeSetProductSubset.lean.inc')+'\n'+read('survey/ScopePrimeSetPowerBound.lean.inc')+'\n'+read('survey/ScopeTotientFactorProduct.lean.inc')+'\n'+read('survey/ScopeTotientPrimePowerProduct.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
  [
    "succ",
    "Nat.totient_prime_pow_succ",
    "∀ {p:Nat}, Peanlib.ScopeListSum.factorPrime p→∀ n:Nat,Peanlib.ScopeListSum.cleanPhiProd (Nat.pow p (n+1))=Nat.pow p n*(p-1)",
    "",
    "\n  intro p hp n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro factors extra\n  apply factors\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro unique rest\n  apply rest\n  intro next sorted\n  apply extra\n  intro total rest\n  apply rest\n  intro old rest\n  apply rest\n  intro new rest\n  apply rest\n  intro one zero\n  exact bad (phiPrimePowSuccValue app product base evenLaw advance terminal leastPrime occurs total old new one p n hp)"
  ],
  [
    "pow",
    "Nat.totient_prime_pow",
    "∀ {p:Nat}, Peanlib.ScopeListSum.factorPrime p→∀ {n:Nat},0<n→Peanlib.ScopeListSum.cleanPhiProd (Nat.pow p n)=Nat.pow p (n-1)*(p-1)",
    "",
    "\n  intro p hp n hn\n  cases n with\n  | zero => exact False.elim (Nat.not_lt_zero _ hn)\n  | succ n =>\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro factors extra\n    apply factors\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro powerTotal rest\n    apply rest\n    intro unique rest\n    apply rest\n    intro next sorted\n    apply extra\n    intro total rest\n    apply rest\n    intro old rest\n    apply rest\n    intro new rest\n    apply rest\n    intro one zero\n    exact bad (phiPrimePowSuccValue app product base evenLaw advance terminal leastPrime occurs total old new one p n hp)"
  ],
  [
    "dvd",
    "Nat.prod_primeFactors_pow_totient_ediv_dvd",
    "∀ {n:Nat},0<n→Peanlib.ScopeListSum.prodNat ((Peanlib.ScopeListSum.cleanPrimeFactorsList n).dedup.map (fun p=>Nat.pow p (Peanlib.ScopeListSum.cleanPhiProd n/(p-1))))∣Nat.pow n (Peanlib.ScopeListSum.cleanPhiProd n)",
    "",
    "\n  intro n hn\n  let : Decidable (prodNat ((cleanPrimeFactorsList n).dedup.map (fun p=>Nat.pow p (cleanPhiProd n/(p-1))))∣Nat.pow n (cleanPhiProd n)) := cleanDvdDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro factors extra\n  apply factors\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro powerTotal rest\n  apply rest\n  intro unique rest\n  apply rest\n  intro next sorted\n  apply extra\n  intro total rest\n  apply rest\n  intro old rest\n  apply rest\n  intro new rest\n  apply rest\n  intro one zero\n  exact bad (phiPrimePowProductDvd app product n)"
  ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(here('survey','finite-data','totient-factor-product','scope_totient_factor_product_factor'),f)))copyFileSync(join(here('survey','finite-data','totient-factor-product','scope_totient_factor_product_factor'),f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_totient_primepow_product_'+key,dir=batchDir,sourceName=source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-totient-primepow-product',arithmeticStatement:'PA totient prefix-count totality, prime-step coprime and repeated factors, and finite factor list product reconstruction and divisibility; constructive prime-power induction and bounded quotient exponent product divisibility. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
