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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','horner-mod')
const host='import Mathlib.Data.Nat.Digits.Lemmas\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["mod_general","ofDigits_modEq'",`∀ (p q k : Nat), p%k=q%k → ∀ l : List Nat, Peanlib.ScopeListSum.hornerNat p l % k = Peanlib.ScopeListSum.hornerNat q l % k`, ``, `
  intro p q k h l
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
  have ef := hornerScanEnd p l
  have eg := hornerScanEnd q l

  have r1 := remGraphPA p k
  have r2 : RGraphPA q k (p%k) := h.symm ▸ remGraphPA q k
  have result := claim a b c d l.length p q k (f l.length) (g l.length) (p%k) (f l.length%k) (g l.length%k) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step r1 r2 (remGraphPA _ _) (remGraphPA _ _)
  exact bad (ef ▸ eg ▸ result)`],
 ["mod_eq","ofDigits_modEq",`∀ (p k : Nat) (l : List Nat), Peanlib.ScopeListSum.hornerNat p l % k = Peanlib.ScopeListSum.hornerNat (p%k) l % k`, ``, `
  intro p k l
  let q := p%k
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
  have ef := hornerScanEnd p l
  have eg := hornerScanEnd q l

  have result := claim a b c d l.length p q k (f l.length) (g l.length) (f l.length%k) (g l.length%k) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step (remGraphPA p k) (remGraphPA _ _) (remGraphPA _ _)
  exact bad (ef ▸ eg ▸ result)`],
 ["mod","ofDigits_mod",`∀ (p k : Nat) (l : List Nat), Peanlib.ScopeListSum.hornerNat p l % k = Peanlib.ScopeListSum.hornerNat (p%k) l % k`, ``, `
  intro p k l
  let q := p%k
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
  have ef := hornerScanEnd p l
  have eg := hornerScanEnd q l

  have result := claim a b c d l.length p q k (f l.length) (g l.length) (f l.length%k) (g l.length%k) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step (remGraphPA p k) (remGraphPA _ _) (remGraphPA _ _)
  exact bad (ef ▸ eg ▸ result)`],
 ["mod_head","ofDigits_mod_eq_head!",`∀ (b : Nat) (l : List Nat), Peanlib.ScopeListSum.hornerNat b l % b = @List.head! Nat ⟨0⟩ l % b`, ``, `
  intro b l
  apply Decidable.byContradiction
  intro bad
  cases l with
  | nil =>
    exact bad (Replay.exportedNegative b 0 0 ((0+b*0)%b) (0%b) (remGraphPA _ _) (remGraphPA _ _))
  | cons d l =>
    exact bad (Replay.exportedNegative b d (hornerNat b l) ((d+b*hornerNat b l)%b) (d%b) (remGraphPA _ _) (remGraphPA _ _))`],
 ["div_tail","ofDigits_div_eq_ofDigits_tail",`∀ {p : Nat}, 0<p → ∀ digits : List Nat, (∀ l ∈ digits, l<p) → Peanlib.ScopeListSum.hornerNat p digits / p = Peanlib.ScopeListSum.hornerNat p digits.tail`, ``, `
  intro p hp l hl
  apply Decidable.byContradiction
  intro bad
  cases l with
  | nil =>
    exact bad (Replay.exportedNegative p 0 0 ((0+p*0)/p) ((nLtIff _ _).mpr hp) (quotGraphPA _ _))
  | cons d l =>
    exact bad (Replay.exportedNegative p d (hornerNat p l) ((d+p*hornerNat p l)/p) ((nLtIff _ _).mpr (hl d (List.Mem.head _))) (quotGraphPA _ _))`],
 ["singleton","ofDigits_singleton",`∀ {b d : Nat}, Peanlib.ScopeListSum.hornerNat b [d] = d`, ``, `
  intro b d
  exact Replay.exportedNegative b d`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_horner_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.horner_exact_'+key
 const comparison=(key==='div_tail'||key==='singleton'?host:host.replace('intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]','intro e; cases e; exact Nat.div_zero _'))+'\nnamespace Peanlib.ScopeListSum\n'+'theorem horner_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-horner-division-trace',arithmeticStatement:'PA Horner congruence or one-step division graph law; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
