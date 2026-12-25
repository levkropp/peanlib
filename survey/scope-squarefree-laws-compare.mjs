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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','squarefree-laws')
const host='import Mathlib.NumberTheory.ArithmeticFunction.Moebius\nimport Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')+'\n'+read('survey/ScopePrimeFactorsUnique.lean.inc')+'\n'+read('survey/ScopePrimeFactorsRecursion.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopePrimeFactorsCardinality.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSorted.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSublist.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSubperm.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSquarefree.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMultiplicative.lean.inc')+'\n'+read('survey/ScopePrimeFactorsCoprime.lean.inc')+'\n'+read('survey/ScopePrimeFactorsDistinctCardPrime.lean.inc')+'\n'+read('survey/ScopePrimeFactorsDistinctPrimePow.lean.inc')+'\n'+read('survey/ScopeMinSqFac.lean.inc')+'\n'+read('survey/ScopeMinSqFacCorrect.lean.inc')+'\n'+read('survey/ScopeMoebius.lean.inc').replaceAll('apply Replay.exportedNegative\n    intro candidate rest','apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest')+'\n'+read('survey/ScopeSquarefreeLaws.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
  [
    "prime_sq",
    "Nat.squarefree_iff_prime_squarefree",
    "∀ {n : Nat}, Peanlib.ScopeListSum.cleanSquarefree n ↔ ∀ p : Nat,Peanlib.ScopeListSum.CleanNatPrime p→¬p*p∣n",
    "",
    "\n  intro n\n  constructor\n  · intro h p hp hd\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact (sqSquarefreePrimeSquares laws n).mp h p hp hd\n  · intro h\n    let : Decidable (cleanSquarefree (n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqSquarefreePrimeSquares laws n).mpr h)"
  ],
  [
    "two",
    "Nat.squarefree_two",
    "Peanlib.ScopeListSum.cleanSquarefree 2",
    "",
    "\n  let : Decidable (cleanSquarefree (2)) := cleanSquarefreeDec _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro base extras\n  apply base\n  intro candidate rest\n  apply rest\n  intro start rest\n  apply rest\n  intro transfer rest\n  apply rest\n  intro promote rest\n  apply rest\n  intro strip rest\n  apply rest\n  intro stop rest\n  apply rest\n  intro nonunit rest\n  apply rest\n  intro quot rest\n  apply rest\n  intro two primeDvd\n  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n  apply extras\n  intro primeLaw rest\n  apply rest\n  intro productLaw rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro bounded powerTotal\n  exact bad (sqPrimeSquarefree laws primeLaw 2 (sqPrimeGraphRead 2 laws.two))"
  ],
  [
    "power",
    "Nat.squarefree_pow_iff",
    "∀ {n k : Nat}, n≠1→k≠0→(Peanlib.ScopeListSum.cleanSquarefree (Nat.pow n k) ↔ Peanlib.ScopeListSum.cleanSquarefree n ∧ k=1)",
    "",
    "\n  intro n k hn hk\n  constructor\n  · intro h\n    let : Decidable (cleanSquarefree (n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqPowerValue laws powerTotal powerLaw n k hn hk).mp h)\n  · intro h\n    let : Decidable (cleanSquarefree (Nat.pow n k)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqPowerValue laws powerTotal powerLaw n k hn hk).mpr h)"
  ],
  [
    "mul",
    "Nat.squarefree_mul",
    "∀ {m n : Nat}, Nat.Coprime m n→(Peanlib.ScopeListSum.cleanSquarefree (m*n) ↔ Peanlib.ScopeListSum.cleanSquarefree m ∧ Peanlib.ScopeListSum.cleanSquarefree n)",
    "",
    "\n  intro m n cop\n  constructor\n  · intro h\n    let : Decidable (cleanSquarefree (m)) := cleanSquarefreeDec _\n    let : Decidable (cleanSquarefree (n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad (((sqProductValue laws productLaw m n).mp h).2)\n  · intro h\n    let : Decidable (cleanSquarefree (m*n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqProductValue laws productLaw m n).mpr ⟨cop,h.1,h.2⟩)"
  ],
  [
    "cop",
    "Nat.coprime_of_squarefree_mul",
    "∀ {m n : Nat}, Peanlib.ScopeListSum.cleanSquarefree (m*n)→Nat.Coprime m n",
    "",
    "\n  intro m n h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro base extras\n  apply base\n  intro candidate rest\n  apply rest\n  intro start rest\n  apply rest\n  intro transfer rest\n  apply rest\n  intro promote rest\n  apply rest\n  intro strip rest\n  apply rest\n  intro stop rest\n  apply rest\n  intro nonunit rest\n  apply rest\n  intro quot rest\n  apply rest\n  intro two primeDvd\n  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n  apply extras\n  intro primeLaw rest\n  apply rest\n  intro productLaw rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro bounded powerTotal\n  exact bad (((sqProductValue laws productLaw m n).mp h).1)"
  ],
  [
    "mul_iff",
    "Nat.squarefree_mul_iff",
    "∀ {m n : Nat}, Peanlib.ScopeListSum.cleanSquarefree (m*n) ↔ Nat.Coprime m n ∧ Peanlib.ScopeListSum.cleanSquarefree m ∧ Peanlib.ScopeListSum.cleanSquarefree n",
    "",
    "\n  intro m n\n  constructor\n  · intro h\n    let : Decidable (cleanSquarefree (m)) := cleanSquarefreeDec _\n    let : Decidable (cleanSquarefree (n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqProductValue laws productLaw m n).mp h)\n  · intro h\n    let : Decidable (cleanSquarefree (m*n)) := cleanSquarefreeDec _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro base extras\n    apply base\n    intro candidate rest\n    apply rest\n    intro start rest\n    apply rest\n    intro transfer rest\n    apply rest\n    intro promote rest\n    apply rest\n    intro strip rest\n    apply rest\n    intro stop rest\n    apply rest\n    intro nonunit rest\n    apply rest\n    intro quot rest\n    apply rest\n    intro two primeDvd\n    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n    apply extras\n    intro primeLaw rest\n    apply rest\n    intro productLaw rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro bounded powerTotal\n    exact bad ((sqProductValue laws productLaw m n).mpr h)"
  ],
  [
    "mu_prime",
    "ArithmeticFunction.moebius_apply_prime",
    "∀ {p : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→Peanlib.ScopeListSum.cleanMoebius p=-1",
    "",
    "\n  intro p hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro base extras\n  apply base\n  intro candidate rest\n  apply rest\n  intro start rest\n  apply rest\n  intro transfer rest\n  apply rest\n  intro promote rest\n  apply rest\n  intro strip rest\n  apply rest\n  intro stop rest\n  apply rest\n  intro nonunit rest\n  apply rest\n  intro quot rest\n  apply rest\n  intro two primeDvd\n  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n  apply extras\n  intro primeLaw rest\n  apply rest\n  intro productLaw rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro bounded powerTotal\n  exact bad (moebiusPrimeValue laws primeLaw p hp)"
  ],
  [
    "mu_pow",
    "ArithmeticFunction.moebius_apply_prime_pow",
    "∀ {p k : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→k≠0→(Peanlib.ScopeListSum.cleanMoebius (Nat.pow p k)=(if k=1 then -1 else 0))",
    "",
    "\n  intro p k hp hk\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro base extras\n  apply base\n  intro candidate rest\n  apply rest\n  intro start rest\n  apply rest\n  intro transfer rest\n  apply rest\n  intro promote rest\n  apply rest\n  intro strip rest\n  apply rest\n  intro stop rest\n  apply rest\n  intro nonunit rest\n  apply rest\n  intro quot rest\n  apply rest\n  intro two primeDvd\n  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n  apply extras\n  intro primeLaw rest\n  apply rest\n  intro productLaw rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro bounded powerTotal\n  exact bad (moebiusPrimePowValue laws primeLaw powerTotal powerLaw p k hp hk)"
  ],
  [
    "mu_not_prime",
    "ArithmeticFunction.moebius_apply_isPrimePow_not_prime",
    "∀ {n : Nat}, Peanlib.ScopeListSum.CleanPrimePow n→(¬Peanlib.ScopeListSum.CleanNatPrime n)→Peanlib.ScopeListSum.cleanMoebius n=0",
    "",
    "\n  intro n hn notPrime\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro base extras\n  apply base\n  intro candidate rest\n  apply rest\n  intro start rest\n  apply rest\n  intro transfer rest\n  apply rest\n  intro promote rest\n  apply rest\n  intro strip rest\n  apply rest\n  intro stop rest\n  apply rest\n  intro nonunit rest\n  apply rest\n  intro quot rest\n  apply rest\n  intro two primeDvd\n  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩\n  apply extras\n  intro primeLaw rest\n  apply rest\n  intro productLaw rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro bounded powerTotal\n  exact bad (moebiusPrimePowNotPrime laws primeLaw powerTotal powerLaw n hn notPrime)"
  ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_squarefree_laws',f)))copyFileSync(join(stage,'scope_squarefree_laws',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_squarefree_laws_'+key,dir=batchDir,sourceName=source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-squarefree-laws',arithmeticStatement:'PA squarefree search correctness, prime squarefree theorem, exact coprime product characterization, prime-power exclusion and bounded square-factor witnesses, with power graph totality; realized by exact normalized natural Squarefree and signed Möbius computations. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
