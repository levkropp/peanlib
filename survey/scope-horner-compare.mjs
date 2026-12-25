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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','horner')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ['append','ofDigits_append',`∀ {b : Nat} {l1 l2 : List Nat}, ${H} b (l1++l2) = ${H} b l1 + Nat.pow b l1.length * ${H} b l2`,
  '∀ {b : Nat} {l1 l2 : List Nat}, Nat.ofDigits b (l1++l2) = Nat.ofDigits b l1 + b^l1.length*Nat.ofDigits b l2',`
  intro b l1 l2
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  exact bad (affineValue app claim b l1 l2)`],
 ['append_zero','ofDigits_append_zero',`∀ {b : Nat} (l : List Nat), ${H} b (l++[0]) = ${H} b l`,
  '∀ {b : Nat} (l : List Nat), Nat.ofDigits b (l++[0]) = Nat.ofDigits b l',`
  intro b l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  exact bad (zeroOffsetValue app claim b l [0] (hornerSingleton b 0))`],
 ['replicate_zero','ofDigits_replicate_zero',`∀ {b k : Nat}, ${H} b (List.replicate k 0) = 0`,
  '∀ {b k : Nat}, Nat.ofDigits b (List.replicate k 0) = 0',`
  intro b k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  exact bad (replicateZeroValue app claim b k)`],
 ['append_replicate_zero','ofDigits_append_replicate_zero',`∀ {b k : Nat} (l : List Nat), ${H} b (l++List.replicate k 0) = ${H} b l`,
  '∀ {b k : Nat} (l : List Nat), Nat.ofDigits b (l++List.replicate k 0) = Nat.ofDigits b l',`
  intro b k l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app both
  apply both
  intro zero offset
  exact bad (zeroOffsetValue app offset b l (List.replicate k 0) (replicateZeroValue app zero b k))`],
 ['reverse_cons','ofDigits_reverse_cons',`∀ {b : Nat} (l : List Nat) (d : Nat), ${H} b (d::l).reverse = ${H} b l.reverse + Nat.pow b l.length*d`,
  '∀ {b : Nat} (l : List Nat) (d : Nat), Nat.ofDigits b (d::l).reverse = Nat.ofDigits b l.reverse + b^l.length*d',`
  intro b l d
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  have p := affineValue app claim b l.reverse [d]
  rw [reverseLen,hornerSingleton] at p
  exact bad ((congrArg (hornerNat b) (reverseCons d l)).trans p)`],
 ['reverse_zero','ofDigits_reverse_zero_cons',`∀ {b : Nat} (l : List Nat), ${H} b (0::l).reverse = ${H} b l.reverse`,
  '∀ {b : Nat} (l : List Nat), Nat.ofDigits b (0::l).reverse = Nat.ofDigits b l.reverse',`
  intro b l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  exact bad ((congrArg (hornerNat b) (reverseCons 0 l)).trans (zeroOffsetValue app claim b l.reverse [0] (hornerSingleton b 0)))`],
 ['one','ofDigits_one',`∀ (l : List Nat), ${H} 1 l = ${S} l`,
  '(l : List Nat) → Nat.ofDigits 1 l = l.sum',`
  intro l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let f := hornerScan 1 l 0
  let g := foldScan (fun x d => d+x) l.reverse 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have step := joint2Law (F:=hStep 1) (G:=fun x d=>d+x) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl)
  have p := claim a b c d l.length (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef := hornerScanEnd 1 l
  have eg : g l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  exact bad (ef.symm.trans (p.trans eg))`],
 ['monotone','ofDigits_monotone',`∀ {p q : Nat} (l : List Nat), p ≤ q → ${H} p l ≤ ${H} q l`,
  '∀ {p q : Nat} (l : List Nat), p ≤ q → Nat.ofDigits p l ≤ Nat.ofDigits q l',`
  intro p q l hpq
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let f := hornerScan p l 0
  let g := hornerScan q l 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have step := joint2Law (F:=hStep p) (G:=hStep q) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl)
  have result := (nLeIff _ _).mp (claim a b c d l.length p q (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step ((nLeIff _ _).mpr hpq))
  have ef := hornerScanEnd p l
  have eg := hornerScanEnd q l
  exact bad (eg ▸ (ef ▸ result))`],
 ['sum_bound','sum_le_ofDigits',`∀ {p : Nat} (l : List Nat), 1 ≤ p → ${S} l ≤ ${H} p l`,
  '∀ {p : Nat} (l : List Nat), 1 ≤ p → l.sum ≤ Nat.ofDigits p l',`
  intro p l hp
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let f := foldScan (fun x d=>d+x) l.reverse 0
  let g := hornerScan p l 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have step := joint2Law (F:=fun x d=>d+x) (G:=hStep p) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl)
  have result := (nLeIff _ _).mp (claim a b c d l.length p (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step ((nLeIff _ _).mpr hp))
  have ef : f l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  have eg := hornerScanEnd p l
  exact bad (eg ▸ (ef ▸ result))`],
 ['scale','mul_ofDigits',`∀ (n : Nat) {b : Nat} {l : List Nat}, n * ${H} b l = ${H} b (l.map (n*·))`,
  '∀ (n : Nat) {b : Nat} {l : List Nat}, n * Nat.ofDigits b l = Nat.ofDigits b (l.map (n*·))',`
  intro n b l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let r := l.map (n*·)
  let f := hornerScan b l 0
  let g := hornerScan b r 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have rg : ∀ i, i<l.length → g (i+1)=hStep b (g i) (n*δ i) := by
    intro i hi
    have h' : i<l.reverse.length := (reverseLen l).symm ▸ hi
    have hd : readNat r.reverse i=n*δ i := by
      change readNat (l.map (n*·)).reverse i=n*δ i
      rw [reverseMap]
      exact readMap (n*·) l.reverse i h'
    exact congrArg (hStep b (g i)) hd
  have step := joint2Law (F:=hStep b) (G:=fun x d=>hStep b x (n*d)) (δ:=δ) tf tg (fun _ _=>rfl) rg
  have res := claim a c d e l.length b n (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef := hornerScanEnd b l
  have eg : g l.length=hornerNat b r := (congrArg g (mapLen (n*·) l).symm).trans (hornerScanEnd b r)
  exact bad ((congrArg (n*·) ef).symm.trans (res.symm.trans eg))`],
 ['bound','ofDigits_lt_base_pow_length',`∀ {b : Nat} {l : List Nat}, 1 < b → (∀ x ∈ l, x < b) → ${H} b l < Nat.pow b l.length`,
  '∀ {b : Nat} {l : List Nat}, 1 < b → (∀ x ∈ l, x < b) → Nat.ofDigits b l < b^l.length',`
  intro b l _hb hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let f := hornerScan b l 0
  let g := fun i=>Nat.pow b i
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have step := joint2BoundLaw (F:=hStep b) (G:=fun x _=>x*b) (m:=b) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl) (fun i hi=>hl _ (readReverseMem l i hi))
  have result := (nLtIff _ _).mp (claim a c d e l.length b (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)
  exact bad (hornerScanEnd b l ▸ result)`],
 ['bound_prime',"ofDigits_lt_base_pow_length'",`∀ {b : Nat} {l : List Nat}, (∀ x ∈ l, x < b+2) → ${H} (b+2) l < Nat.pow (b+2) l.length`,
  '∀ {b : Nat} {l : List Nat}, (∀ x ∈ l, x < b+2) → Nat.ofDigits (b+2) l < (b+2)^l.length',`
  intro b l hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let p := b+2
  let f := hornerScan p l 0
  let g := fun i=>Nat.pow p i
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have step := joint2BoundLaw (F:=hStep p) (G:=fun x _=>x*p) (m:=p) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl) (fun i hi=>hl _ (readReverseMem l i hi))
  have result := (nLtIff _ _).mp (claim a c d e l.length p (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)
  exact bad (hornerScanEnd p l ▸ result)`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_horner_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.horner_exact_'+key
 const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+'theorem horner_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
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
 writeFileSync(join(dir,'FiniteExact.lean'),comparison);writeFileSync(join(dir,'CheckNormalizedExact.lean'),audit)
 const env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
 const lean=(args,env)=>run('lean',args,{cwd:dir,env})
 if(!existsSync(join(dir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
 const cmp=lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env)
 assert.equal(cmp,expectedLog([proof]))
 const report=lean(['CheckNormalizedExact.lean'],env),rawDeps=JSON.parse(report.split('\n')[0]);assert.equal(report,JSON.stringify(rawDeps)+'\n'+expectedLog([proof]))
 const normalized=rawDeps.length>0
 const fresh=normalized?audit:`import FiniteExact\nexample : ${literal} := ${proof}\n#print axioms ${proof}\n`
 writeFileSync(join(dir,'CheckFiniteExact.lean'),fresh)
 const exact=lean(['CheckFiniteExact.lean'],env);assert.equal(exact,normalized?report:expectedLog([proof]))
 const dest=join(out,id);mkdirSync(dest,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','FiniteExact.lean','CheckFiniteExact.lean'])copyFileSync(join(dir,f),join(dest,f))
 const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
 const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
 const exactImport={theorem:proof,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-beta-horner-trace',arithmeticStatement:'Finite PA Horner accumulator trace law with bundled beta_append totality; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
