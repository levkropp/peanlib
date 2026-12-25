// Re-audit the original unmodified Mathlib type and the saved normalized PA
// theorem in a fresh Lean process. Preserve raw type dependencies rather than
// reporting the original syntax as axiom-free. No primary ledger edits.
import {readFileSync,writeFileSync,copyFileSync,readdirSync,existsSync} from 'node:fs'
import {join,resolve,delimiter,relative} from 'node:path'
import {json,read,here,sha,pretty,runAsync,run} from '../tools/environment.mjs'
import {expectedLog} from '../tools/records.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
const cases=[
 ['list-sums','sum_const','∀ (m n : Nat), Peanlib.ScopeListSum.sumNat (List.replicate m n) = m*n'],
 ['list-sums','length_sum','∀ (l : List Nat), (∀ i ∈ l, 1 ≤ i) → l.length ≤ Peanlib.ScopeListSum.sumNat l'],
 ['list-fold-more','head_tail_sum','∀ (l : List Nat), Peanlib.ScopeListSum.headNat l + Peanlib.ScopeListSum.sumNat l.tail = Peanlib.ScopeListSum.sumNat l'],
 ['list-fold-more','head_le_sum','∀ (l : List Nat), Peanlib.ScopeListSum.headNat l ≤ Peanlib.ScopeListSum.sumNat l'],
 ['list-fold-more','tail_sum','∀ (l : List Nat), Peanlib.ScopeListSum.sumNat l.tail = Peanlib.ScopeListSum.sumNat l - Peanlib.ScopeListSum.headNat l'],
 ['list-fold-more','sum_mod','∀ (l : List Nat) (m : Nat), Peanlib.ScopeListSum.sumNat l % m = Peanlib.ScopeListSum.sumNat (l.map (· % m)) % m'],
 ['list-fold-more','prod_mod','∀ (l : List Nat) (m : Nat), Peanlib.ScopeListSum.prodNat l % m = Peanlib.ScopeListSum.prodNat (l.map (· % m)) % m']
]
const prefix='survey/finite-data/'
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[1]))
function aliasCode(source,proof){return `import FiniteExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := \`${source}
  let proof := \`${proof}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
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
`}
async function audit([family,key,normalizedType]){
 const id='scope_list_'+key,relbase=prefix+family+'/',frag=relbase+'evidence-fragment-'+key+'.json',dest=here(relbase,id),dir=join(stage,id)
 const entry=json(frag),e=entry.paCertificate.exact_import,source=entry.source,proof=e.theorem,code=aliasCode(source,proof)
 // Source bytes must match the already independently compiled exact module.
 // Compile it again to preclude reuse of an older olean; the saved PA replay
 // also remains bound to its original receipt and previous standalone audit.
 assert.equal(sha(read(e.comparison_path)),e.comparison_sha256)
 assert.equal(sha(readFileSync(join(dir,'FiniteExact.lean'),'utf8').replaceAll('\r\n','\n')),e.comparison_sha256)
 assert.equal(sha(readFileSync(join(dir,'Replay.lean'),'utf8').replaceAll('\r\n','\n')),entry.paCertificate.replay_sha256)
 const env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
 if(!existsSync(join(dir,'Replay.olean')))await runAsync('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
 const cmp=await runAsync('lean',['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],{cwd:dir,env})
 assert.equal(cmp,expectedLog([proof]),source+' exact theorem axiom report')
 const auditName='CheckNormalizedExact.lean';writeFileSync(join(dir,auditName),code)
 const log=await runAsync('lean',[auditName],{cwd:dir,env})
 const rawDeps=JSON.parse(log.split('\n')[0]);assert.ok(Array.isArray(rawDeps)&&rawDeps.every(x=>typeof x==='string'))
 assert.equal(log,JSON.stringify(rawDeps)+'\n'+expectedLog([proof]),source+' unexpected report bytes')
 if(rawDeps.length){
    entry.normalized=true;entry.mathlibTypeAxioms=rawDeps;entry.normalizedType=normalizedType
    writeFileSync(join(dest,'CheckFiniteExact.lean'),code);writeFileSync(join(dest,'ExactImport.log'),log)
    e.fresh_import_sha256=sha(code);e.normalized=true;e.source_type_axioms=rawDeps;e.normalized_type=normalizedType;e.fresh_check_kind='kernel_defeq_typed_let'
    e.fresh_import_report_path=relbase+id+'/ExactImport.log';e.fresh_import_report_sha256=sha(log)
    writeFileSync(here(frag),pretty(entry))
 }
 console.log(source+' '+JSON.stringify(rawDeps)+' saved proof axioms=[]; typed let checked')
 return entry
}
let at=0;await Promise.all(Array.from({length:Math.min(3,selected.length)},async()=>{while(at<selected.length){const row=selected[at++];await audit(row)}}))
// Rebuild all fragment views from the per-source evidence. The idempotent
// standard ledger checks can then be invoked separately in the target checkout.
for(const family of ['list-sums','list-fold-more']){
 const dir=prefix+family+'/',all=cases.filter(c=>c[0]===family).sort((a,b)=>a[1].localeCompare(b[1])).map(c=>json(dir+'evidence-fragment-'+c[1]+'.json'))
 const original=json(dir+'evidence-fragment.json')
 writeFileSync(here(dir+'evidence-fragment.json'),pretty({...original,entries:all}))
 if(family==='list-fold-more'){
   const offset=all.filter(e=>['List.headI_add_tail_sum','List.headI_le_sum','List.tail_sum'].includes(e.source))
   writeFileSync(here(dir+'offset-fragment.json'),pretty({...original,entries:offset}))
 }
}
const combined=cases.map(c=>json(prefix+c[0]+'/evidence-fragment-'+c[1]+'.json'))
const base=json(prefix+'list-sums/evidence-fragment.json')
writeFileSync(here(prefix+'normalized-list-fold-fragment.json'),pretty({...base,entries:combined}))
console.log(`Normalized audit metadata written for ${combined.filter(e=>e.normalized).length} of ${combined.length} rows.`)

