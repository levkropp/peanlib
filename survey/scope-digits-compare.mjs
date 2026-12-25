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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','digits')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["add","digits_add",`∀ (b : Nat), 1<b → ∀ (x y : Nat), x<b → (x≠0 ∨ y≠0) → Peanlib.ScopeListSum.cleanDigits b (x+b*y)=x::Peanlib.ScopeListSum.cleanDigits b y`, ``, `
  intro b hb x y hx hxy
  let n := x+b*y
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
  have hn : 0<n := by
    cases hxy with
    | inl h => exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _)
    | inr h => exact Nat.lt_of_lt_of_le (Nat.mul_pos bp (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
  have p : n/b=y ∧ n%b=x := by
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative b x y (n/b) (n%b) ((nLtIff _ _).mpr hx) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb hn).trans (congrArg₂ List.cons p.2 (congrArg (cleanDigits b) p.1))`],
 ["small","digits_of_lt",`∀ (b x : Nat), x≠0 → x<b → Peanlib.ScopeListSum.cleanDigits b x=[x]`, ``, `
  intro b x hx hxb
  have hp := Nat.pos_of_ne_zero hx
  have hb : 1<b := Nat.lt_of_le_of_lt hp hxb
  have p : x/b=0 ∧ x%b=x := by
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative b x (x/b) (x%b) ((nLtIff _ _).mpr hxb) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb hp).trans (congrArg₂ List.cons p.2 ((congrArg (cleanDigits b) p.1).trans (cleanDigitsZero b)))`] ,
 ['inverse','ofDigits_digits',`∀ (b n : Nat), Peanlib.ScopeListSum.hornerNat b (Peanlib.ScopeListSum.cleanDigits b n)=n`, '',`
  intro b n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app laws
  apply laws
  intro trace rest
  apply rest
  intro unary zeroCase
  cases b with
  | zero =>
    cases n with
    | zero => exact bad rfl
    | succ n => exact bad (zeroCase (n+1))
  | succ b =>
    cases b with
    | zero =>
      let l := List.replicate n 1
      let f := hornerScan 1 l 0
      apply tableExists app f (n+1)
      intro a no
      apply no
      intro c tf
      have ts := unaryStepLaw tf
      have result := unary a c n (f n) (firstCell tf) (lastCell tf) ts
      have p : f n=hornerNat 1 l := (congrArg f (lenReplicateNat n 1).symm).trans (hornerScanEnd 1 l)
      exact bad (p.symm.trans result)
    | succ b =>
      let p := b+2
      have hp : 2≤p := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      let l := cleanDigits p n
      let f := hornerScan p l 0
      let g := fun i=>quotientScan p n (l.length-i)
      apply withTwoTables app l.length f g
      intro a c d e tf tg
      have g0 : g 0=0 := quotientEnd p n hp
      have gn : g l.length=n := congrArg (quotientScan p n) (Nat.sub_self l.length)
      have st := firstCell tg
      have en := lastCell tg
      have res := trace a c d e l.length p (f l.length) (g l.length) (firstCell tf) (Eq.mp (congrArg (Cell d e 0) g0) st) (lastCell tf) en (reverseQuotientStepLaw p n hp a c d e tf tg)
      exact bad ((hornerScanEnd p l).symm.trans (res.trans gn))`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_digits_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 const comparison=(host+(key==='inverse'?'\n'+read('survey/ScopeDigitsInverse.lean.inc'):'') )+'\nnamespace Peanlib.ScopeListSum\n'+'theorem digits_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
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
 for(const f of ['Arithmetic.lean','arithmetic.json'])if(existsSync(join(dir,f)))copyFileSync(join(dir,f),join(dest,f))
 const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
 const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
 const exactImport={theorem:proof,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-digits-division',arithmeticStatement:'PA quotient/remainder graph and the kernel-definitional normalized well-founded digits recursion; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
