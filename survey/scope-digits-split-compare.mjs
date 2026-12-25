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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','digits-split')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeDigitsDerived.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopeDigitsComposed.lean.inc')+'\n'+read('survey/ScopeDigitsSplit.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["div_drop","ofDigits_div_pow_eq_ofDigits_drop",`∀ {p : Nat} (i : Nat), 0<p → ∀ l : List Nat, (∀ x∈l, x<p) → Peanlib.ScopeListSum.hornerNat p l/Nat.pow p i=Peanlib.ScopeListSum.hornerNat p (l.drop i)`, ``, `
  intro p i hp l hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app laws
  apply laws
  intro aff rest
  apply rest
  intro bound rest
  apply rest
  intro mono split
  exact bad (digitSplitValue app aff bound mono split p i l hp hl).1`],
 ["mod_take","ofDigits_mod_pow_eq_ofDigits_take",`∀ {p : Nat} (i : Nat), 0<p → ∀ l : List Nat, (∀ x∈l, x<p) → Peanlib.ScopeListSum.hornerNat p l%Nat.pow p i=Peanlib.ScopeListSum.hornerNat p (l.take i)`, ``, `
  intro p i hp l hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app laws
  apply laws
  intro aff rest
  apply rest
  intro bound rest
  apply rest
  intro mono split
  exact bad (digitSplitValue app aff bound mono split p i l hp hl).2`],
 ["self_div","self_div_pow_eq_ofDigits_drop",`∀ {p : Nat} (i n : Nat), 2≤p → n/Nat.pow p i=Peanlib.ScopeListSum.hornerNat p ((Peanlib.ScopeListSum.cleanDigits p n).drop i)`, ``, `
  intro p i n hp
  let l := cleanDigits p n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app laws
  apply laws
  intro trace rest
  apply rest
  intro unary rest
  apply rest
  intro zeroCase rest
  apply rest
  intro member rest
  apply rest
  intro aff rest
  apply rest
  intro bound rest
  apply rest
  intro mono split
  have pos : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) hp
  have e := inverseValue app trace unary zeroCase p n
  have v := digitSplitValue app aff bound mono split p i l pos (fun x hx=>digitBoundValue app member hp hx)
  exact bad (Eq.mp (congrArg (fun z=>z/Nat.pow p i=hornerNat p (l.drop i)) e) v.1)`],
 ["self_mod","self_mod_pow_eq_ofDigits_take",`∀ {p : Nat} (i n : Nat), 2≤p → n%Nat.pow p i=Peanlib.ScopeListSum.hornerNat p ((Peanlib.ScopeListSum.cleanDigits p n).take i)`, ``, `
  intro p i n hp
  let l := cleanDigits p n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app laws
  apply laws
  intro trace rest
  apply rest
  intro unary rest
  apply rest
  intro zeroCase rest
  apply rest
  intro member rest
  apply rest
  intro aff rest
  apply rest
  intro bound rest
  apply rest
  intro mono split
  have pos : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) hp
  have e := inverseValue app trace unary zeroCase p n
  have v := digitSplitValue app aff bound mono split p i l pos (fun x hx=>digitBoundValue app member hp hx)
  exact bad (Eq.mp (congrArg (fun z=>z%Nat.pow p i=hornerNat p (l.take i)) e) v.2)`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_digits_split_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 mkdirSync(dir,{recursive:true}); for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean'])if(existsSync(join(stage,key.startsWith('self')?'scope_digits_split_self':'scope_digits_split_general',f)))copyFileSync(join(stage,key.startsWith('self')?'scope_digits_split_self':'scope_digits_split_general',f),join(dir,f));
 const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+'theorem digits_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-digits-take-drop',arithmeticStatement:'PA finite Horner split, power-table monotonicity, digit bounds, and quotient/remainder uniqueness; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
