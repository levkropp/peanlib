// Run from a checkout with a built Peanis executable.
import assert from 'node:assert/strict'
import {availableParallelism} from 'node:os'
import {here,read,json,runAsync,line,save,cli,trialSession,peanis} from './environment.mjs'
import {inventory,receipt,paths,checkerPin,leanPin,expectedLog} from './records.mjs'
import {refreshLibrary,specialize,link,formula,auditLibrary} from './library.mjs'
import {exportPremise} from './premise.mjs'
import {request} from './proofs.mjs'

const quick=process.argv.includes('--quick')
const cores=Math.max(1,availableParallelism())
const jobs=process.env.PEANLIB_JOBS??String(Math.max(1,Math.min(16,cores)))
const testJobs=Number(process.env.PEANLIB_TEST_JOBS??Math.max(1,Math.min(16,cores)))
assert.ok(/^([1-9]|1[0-6])$/.test(jobs),'PEANLIB_JOBS must be 1..16')
assert.ok(Number.isSafeInteger(testJobs)&&testJobs>=1&&testJobs<=16,'PEANLIB_TEST_JOBS must be 1..16')
assert.ok(process.argv.slice(2).every(f=>f==='--quick'))
async function show(promise){
  const out=(await promise).trimEnd()
  if(out)console.log(out)
  return out
}
const node=(...args)=>show(runAsync(process.execPath,args,{timeout:21600000}))
const nodeEnv=(env,...args)=>show(runAsync(process.execPath,args,{timeout:21600000,env}))
async function pool(tasks,limit=testJobs){
  let next=0,first
  async function worker(){
    while(!first&&next<tasks.length){
      const task=tasks[next++]
      try{await task()}catch(e){first??=e}
    }
  }
  await Promise.all(Array.from({length:Math.min(limit,tasks.length)},worker))
  if(first)throw first
}
const quickSuite=[
  ()=>node('tools/contract.mjs'),
  ()=>node('tests/inventory.mjs'),
  ()=>node('tests/scope-coverage.mjs'),
  ()=>node('tests/source-certificate.mjs'),
  ()=>node('tests/composed-certificate.mjs'),
  ()=>node('tests/source-certificate-audit.mjs'),
  ()=>node('tests/supplemental-type-dependencies.mjs'),
  ()=>node('tests/scope-ui.mjs'),
  ()=>node('tests/observatory-ui.mjs'),
  ()=>node('tests/source-names.mjs'),
  ()=>node('tests/grouped-throughput.mjs'),
  ()=>node('tests/receipt-index.mjs'),
  ()=>node('tests/checked-receipts.mjs'),
  ()=>node('tests/semantic-evidence.mjs'),
  ()=>node('tests/merge-scope-evidence.mjs'),
  ()=>node('tests/scope-ledger-storage.mjs'),
  ()=>node('tests/scope-home.mjs'),
  ()=>node('tests/landmarks-source.mjs'),
  ()=>node('tests/unindexed-landmark-evidence.mjs'),
  ()=>node('tests/landmarks-ui.mjs'),
  ()=>node('tests/scope-details.mjs'),
  ()=>node('survey/targets.mjs','--screen'),
  ()=>node('tests/linear.mjs'),
  ()=>node('tests/arithmetic.mjs'),
  ()=>node('tests/rewrite.mjs'),
  ()=>node('tests/mcp.mjs')
]
leanPin()
checkerPin()
const ids=inventory()
const quickRun=pool(quickSuite)
quickRun.catch(()=>{})
for(const id of ids){
  assert.deepEqual(request(id),json(paths(id).proof))
  assert.equal(receipt(id).theory,'pa')
}
const {rows}=refreshLibrary()
await auditLibrary(rows)
const basic=read(paths('distance_unique').replay)
const general=read(paths('matrix_selector').replay)
assert.equal(exportPremise(basic),null)
assert.equal(exportPremise(general),'∀ P : Prop, P ∨ ¬P')
assert.throws(()=>exportPremise(basic.replace('\n  exportedNegative\n','\n  unrelated\n')))
assert.throws(()=>exportPremise(general.replace(' (em : ∀ P : Prop, P ∨ ¬P)','')))
assert.throws(()=>exportPremise(basic+basic))
assert.ok(formula('absolute_vandermonde',[1,2,3,4]).closed)
for(const [name,terms] of [['minor_index',[1,1,2]],['minor_turn',[2,0,1]],
    ['permutation',[1,2,0]],['perm_deleted',[1,2,3,4,5,0,4]]]){
  assert.ok(formula(name,terms).closed)
  assert.throws(()=>formula(name,terms.slice(1)))
}
const task=json(paths('matrix_selector').task)
const {formula:F,closed,proof}=specialize(rows,'matrix_selector',[])
assert.ok(closed)
assert.deepEqual(F,task[1])
const draft=['pa',F,proof],linked=link(rows,task,draft)
assert.equal(linked[2][0],'library')
assert.equal(linked[2][1].length,1)
assert.equal(task[2],'?')
assert.throws(()=>link(rows,task,['aca0',F,proof]))
assert.throws(()=>link(rows,task,['pa','bot',proof]))
assert.throws(()=>link(rows,task,['pa',F,['library',[['matrix_selector',F,'?']],proof]]))
assert.throws(()=>specialize(rows,'matrix_selector',[256]))
assert.throws(()=>specialize(rows,'unknown',[]))
assert.throws(()=>formula('matrix_at',[0]))
assert.equal(formula('matrix_at',[0,0,0,0,['v',0]]).closed,false)
assert.equal(formula('matrix_by_rows',[1,0,0,0,0]).closed,true)
assert.equal(formula('matrix_by_columns',[1,0,0,0,0]).closed,true)
assert.deepEqual(json('index.json').names.find(x=>x.name==='finite_injection_size').parameters,
  ['bound','length','code','stride'])
for(const [name,terms] of [['finite_map',[2,3,0,0]],['finite_injective',[2,3,0]],
    ['finite_surjective',[2,3,0,0]],['finite_block_iff',[2,3,7,3]]]){
  assert.equal(formula(name,terms).closed,true)
}
const blk=json(paths('finite_block').task)
const bareBlock=structuredClone(blk)
bareBlock[2]=['use','finite_block']
const combined=link(rows,blk,bareBlock)
assert.deepEqual(combined.slice(0,2),blk.slice(0,2))
const support=combined[2][1].map(([n])=>n)
for(const name of ['array_relocate','finite_injection_size','finite_injective_surjective','finite_block']){
  assert.ok(support.includes(name),name)
}
const minorPin=json(paths('perm_minor_iff').task)
const minorProof=link(rows,minorPin,['pa',minorPin[1],['use','perm_minor_iff']])
assert.deepEqual(minorProof.slice(0,2),minorPin.slice(0,2))
for(const name of ['perm_contract','perm_extend','minor_index_bounds','minor_index_inverse']){
  assert.ok(minorProof[2][1].some(row=>row[0]===name),name)
}
const same=['=',0,0]
await trialSession(async check=>{
  assert.equal((await check(combined)).ok,true)
  const omitted=structuredClone(combined)
  omitted[2][1].splice(support.indexOf('finite_injection_size'),1)
  assert.equal((await check(omitted)).ok,false)
  assert.equal((await check(minorProof)).ok,true)
  const half=structuredClone(minorProof)
  half[2][1].splice(half[2][1].findIndex(row=>row[0]==='perm_extend'),1)
  assert.equal((await check(half)).ok,false)
  const ill=structuredClone(linked)
  ill[2][1][0][2]='?'
  for(const bad of [task,draft,ill,['pa',same,['library',[['unused',same,'?']],'rfl']],
      ['pa',same,['library',[['x',same,['use','y']],['y',same,'rfl']],'rfl']]]){
    assert.equal((await check(bad)).ok,false)
  }
  assert.equal((await check(linked)).ok,true)
})
save('.work/linked.json',line(linked))
const pins=[here('.work/linked.json'),here(paths('matrix_selector').task)]
const r=JSON.parse(cli(['verify',...pins]))
assert.ok(r.ok&&r.kernel&&r.checked.ok&&r.checked.theory==='pa')
assert.equal(r.stdout.replaceAll('\r\n','\n'),expectedLog(['Replay.exportedNegative','Replay.exported']))
const wrong=JSON.parse(cli(['check',pins[0],here(paths('matrix_blocks').task)],1))
assert.equal(wrong.error,'task_mismatch')
// The task pin is enforced by the commands that actually verify and emit,
// not only by a separate check invocation.
for(const command of ['verify','emit']){
  const mismatch=JSON.parse(cli([command,pins[0],here(paths('matrix_blocks').task)],1))
  assert.equal(mismatch.error,'task_mismatch',command+' accepted wrong task')
}
console.log(ids.length,'pinned PA tasks,',rows.length,'portable statements, linkage and pin tests passed')
await quickRun
if(!quick){
  const compareJobs=Math.max(1,Math.min(4,Math.floor(Number(jobs)/2)))
  await pool([
    async()=>{
      const audit=await runAsync('lake',['env','lean','Audit.lean'],{cwd:peanis,timeout:21600000})
      assert.match(audit,/Checked [1-9]\d* project theorems with zero axiom dependencies/)
      console.log(audit.trimEnd().split('\n').at(-1))
    },
    ()=>node('tests/module.mjs'),
    ()=>node('tests/replay-retention.mjs'),
    ()=>node('tests/replay-retention.mjs','--replay-only'),
    ()=>node('tools/tasks.mjs','check'),
    ()=>node('tools/verify.mjs','--jobs',jobs),
    ()=>nodeEnv({...process.env,PEANLIB_JOBS:String(compareJobs)},'survey/compare.mjs','--pure')
  ])
}
console.log('Peanlib '+(quick?'quick':'full')+' checks passed.')
