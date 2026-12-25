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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','sigma-prime-decomp')
const removes={"ScopeDivisorsAntidiagonalList.lean.inc": ["QGraphPA"], "ScopeDivisorScalarGateway.lean.inc": ["dvdModClean", "cleanDvdDec"], "ScopeDivisorScalarMembership.lean.inc": ["DvdGraphPA"], "ScopeDivisorSigma.lean.inc": ["firstCell", "lastCell"]}
const includes=["ScopeListSums.lean.inc", "ScopeListFoldMore.lean.inc", "ScopeHorner.lean.inc", "ScopeListModPA.lean.inc", "ScopeHornerMod.lean.inc", "ScopeDigits.lean.inc", "ScopeDigitsInverse.lean.inc", "ScopeMinFacRoots.lean.inc", "ScopeMinFac.lean.inc", "ScopePrimeFactorsProduct.lean.inc", "ScopeDigitsBounds.lean.inc", "ScopePrimeFactorsLeast.lean.inc", "ScopePrimeFactorsMember.lean.inc", "ScopePrimeFactorsPrimeDvd.lean.inc", "ScopePrimeFactorsUnique.lean.inc", "ScopePrimeFactorsSorted.lean.inc", "ScopePrimeFactorsSublist.lean.inc", "ScopePrimeFactorsSubperm.lean.inc", "ScopePrimeFactorsSquarefree.lean.inc", "ScopeFactorScalarGateway.lean.inc", "ScopePrimeFactorsCount.lean.inc", "ScopePrimeFactorsSquarefreeCount.lean.inc", "ScopePrimeSetProduct.lean.inc", "ScopePrimeSetPowerProduct.lean.inc", "ScopeDivisorsAntidiagonalList.lean.inc", "ScopeDivisorScalarGateway.lean.inc", "ScopeDivisorScalarMembership.lean.inc", "ScopeDivisorSigma.lean.inc", "ScopeDivisorSigmaAppend.lean.inc", "ScopeDivisorsAntidiagonalReverse.lean.inc", "ScopeDivisorPrimePow.lean.inc", "ScopeSigmaCoprimeProduct.lean.inc", "ScopeSigmaPrimeDecomp.lean.inc"]
const host="import Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n"+includes.map(n=>{let t=read("survey/"+n);for(const k of removes[n]??[])t=t.replace(new RegExp("^(?:theorem|abbrev|def) "+k+"\\b.*?(?=^theorem |^abbrev |^def |^end )","ms"),"");return t}).join("\n")
const cases=[
  [
    "sigma",
    "ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul",
    "∀ {k n:Nat},n≠0→Peanlib.ScopeListSum.divisorSigma k n=Peanlib.ScopeListSum.sigmaFactorProduct k n",
    "",
    "\n  intro k n hn\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro fac rest\n  apply rest\n  intro sigma rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro noMul rest\n  apply rest\n  intro noDvd rest\n  apply rest\n  intro primeC dvdT\n  apply fac\n  intro app rr\n  apply rr\n  intro fprod rr\n  apply rr\n  intro member rr\n  apply rr\n  intro base rr\n  apply rr\n  intro evenLaw rr\n  apply rr\n  intro advance rr\n  apply rr\n  intro terminal rr\n  apply rr\n  intro leastPrime rr\n  apply rr\n  intro occurs rr\n  apply rr\n  intro cancel rr\n  apply rr\n  intro total unique\n  apply sigma\n  intro prod rr\n  apply rr\n  intro recover rr\n  apply rr\n  intro right rr\n  apply rr\n  intro left rr\n  apply rr\n  intro symm rr\n  apply rr\n  intro gcdDvd rr\n  apply rr\n  intro power rr\n  apply rr\n  intro onePow rr\n  apply rr\n  intro powerOne rr\n  apply rr\n  intro divTrans rr\n  apply rr\n  intro appS rr\n  apply rr\n  intro bounds rr\n  apply rr\n  intro active rr\n  apply rr\n  intro one powerZero\n  apply pp\n  intro appP rr\n  apply rr\n  intro boundsP rr\n  apply rr\n  intro activeP rr\n  apply rr\n  intro order rr\n  apply rr\n  intro powLaw rr\n  apply rr\n  intro posLaw rr\n  apply rr\n  intro dvdLaw rr\n  apply rr\n  intro strictLaw rr\n  apply rr\n  intro mulLaw rr\n  apply rr\n  intro zeroPowP onePowP\n  exact bad (sigmaFactorProductValue app fprod base evenLaw advance terminal leastPrime occurs total unique bounds active prod recover left symm gcdDvd power one onePow divTrans noMul powLaw posLaw dvdLaw strictLaw mulLaw k n hn)"
  ],
  [
    "card",
    "Nat.card_divisors",
    "∀ {n:Nat},n≠0→(Peanlib.ScopeListSum.divisorNatList n).length=Peanlib.ScopeListSum.prodNat ((Peanlib.ScopeListSum.cleanPrimeFactorsList n).dedup.map (fun p=>Peanlib.FactorizationView.scalarFactor n p+1))",
    "",
    "\n  intro n hn\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro fac rest\n  apply rest\n  intro sigma rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro noMul rest\n  apply rest\n  intro noDvd rest\n  apply rest\n  intro primeC dvdT\n  apply fac\n  intro app rr\n  apply rr\n  intro fprod rr\n  apply rr\n  intro member rr\n  apply rr\n  intro base rr\n  apply rr\n  intro evenLaw rr\n  apply rr\n  intro advance rr\n  apply rr\n  intro terminal rr\n  apply rr\n  intro leastPrime rr\n  apply rr\n  intro occurs rr\n  apply rr\n  intro cancel rr\n  apply rr\n  intro total unique\n  apply sigma\n  intro prod rr\n  apply rr\n  intro recover rr\n  apply rr\n  intro right rr\n  apply rr\n  intro left rr\n  apply rr\n  intro symm rr\n  apply rr\n  intro gcdDvd rr\n  apply rr\n  intro power rr\n  apply rr\n  intro onePow rr\n  apply rr\n  intro powerOne rr\n  apply rr\n  intro divTrans rr\n  apply rr\n  intro appS rr\n  apply rr\n  intro bounds rr\n  apply rr\n  intro active rr\n  apply rr\n  intro one powerZero\n  apply pp\n  intro appP rr\n  apply rr\n  intro boundsP rr\n  apply rr\n  intro activeP rr\n  apply rr\n  intro order rr\n  apply rr\n  intro powLaw rr\n  apply rr\n  intro posLaw rr\n  apply rr\n  intro dvdLaw rr\n  apply rr\n  intro strictLaw rr\n  apply rr\n  intro mulLaw rr\n  apply rr\n  intro zeroPowP onePowP\n  exact bad ((sigmaMapZeroSum app powerZero _).symm.trans ((sigmaFactorProductValue app fprod base evenLaw advance terminal leastPrime occurs total unique bounds active prod recover left symm gcdDvd power one onePow divTrans noMul powLaw posLaw dvdLaw strictLaw mulLaw 0 n hn).trans (sigmaFactorProductZero app powerZero n)))"
  ],
  [
    "sum",
    "Nat.sum_divisors",
    "∀ {n:Nat},n≠0→Peanlib.ScopeListSum.divisorPlainSum n=Peanlib.ScopeListSum.prodNat ((Peanlib.ScopeListSum.cleanPrimeFactorsList n).dedup.map (fun p=>Peanlib.ScopeListSum.sumNat ((List.range (Peanlib.FactorizationView.scalarFactor n p+1)).map (Nat.pow p))))",
    "",
    "\n  intro n hn\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro fac rest\n  apply rest\n  intro sigma rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro noMul rest\n  apply rest\n  intro noDvd rest\n  apply rest\n  intro primeC dvdT\n  apply fac\n  intro app rr\n  apply rr\n  intro fprod rr\n  apply rr\n  intro member rr\n  apply rr\n  intro base rr\n  apply rr\n  intro evenLaw rr\n  apply rr\n  intro advance rr\n  apply rr\n  intro terminal rr\n  apply rr\n  intro leastPrime rr\n  apply rr\n  intro occurs rr\n  apply rr\n  intro cancel rr\n  apply rr\n  intro total unique\n  apply sigma\n  intro prod rr\n  apply rr\n  intro recover rr\n  apply rr\n  intro right rr\n  apply rr\n  intro left rr\n  apply rr\n  intro symm rr\n  apply rr\n  intro gcdDvd rr\n  apply rr\n  intro power rr\n  apply rr\n  intro onePow rr\n  apply rr\n  intro powerOne rr\n  apply rr\n  intro divTrans rr\n  apply rr\n  intro appS rr\n  apply rr\n  intro bounds rr\n  apply rr\n  intro active rr\n  apply rr\n  intro one powerZero\n  apply pp\n  intro appP rr\n  apply rr\n  intro boundsP rr\n  apply rr\n  intro activeP rr\n  apply rr\n  intro order rr\n  apply rr\n  intro powLaw rr\n  apply rr\n  intro posLaw rr\n  apply rr\n  intro dvdLaw rr\n  apply rr\n  intro strictLaw rr\n  apply rr\n  intro mulLaw rr\n  apply rr\n  intro zeroPowP onePowP\n  exact bad ((sigmaMapIdSum _).trans ((sigmaMapOneSum powerOne _).symm.trans ((sigmaFactorProductValue app fprod base evenLaw advance terminal leastPrime occurs total unique bounds active prod recover left symm gcdDvd power one onePow divTrans noMul powLaw posLaw dvdLaw strictLaw mulLaw 1 n hn).trans (sigmaFactorProductOne n))))"
  ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_sigma_prime_decomp',f)))copyFileSync(join(stage,'scope_sigma_prime_decomp',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_sigma_prime_decomp_'+key,dir=batchDir,sourceName=source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-sigma-prime-decomp',arithmeticStatement:'PA simultaneous factorization count and natural exponent uniqueness, coprime divisor grid multiplication, prime-power divisor exponent characterization, prime-indivisibility of disjoint power products; stock finite prime product decomposition and sum/cardinal projection. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
