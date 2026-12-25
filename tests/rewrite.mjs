// Rewriting builds ordinary Peanis derivations. The only authority for a
// solved task is the PA checker and the separate Lean replay.
import assert from 'node:assert/strict'
import {join} from 'node:path'
import {mkdirSync,mkdtempSync,readFileSync,existsSync} from 'node:fs'
import {line,here,read,sha,json,trialSession,run,cli} from '../tools/environment.mjs'
import {link} from '../tools/library.mjs'
import {rewritePlan} from '../tools/rewrite.mjs'
import {specialize} from '../tools/specialize.mjs'
import {expectedLog} from '../tools/records.mjs'
const rows=json('pa.json')
const taskPath='examples/rewrite.task.json',planPath='examples/rewrite.plan.json'
const previewPath='examples/rewrite.preview.json'
const task=json(taskPath),plan=json(planPath),preview=json(previewPath)
const step=plan.steps[0],name=step.name
assert.deepEqual(preview,{steps:plan.steps})
const solved=rewritePlan(rows,task,plan)
assert.deepEqual(solved.draft.slice(0,2),task.slice(0,2))
assert.equal(solved.preview,false)
assert.equal(rewritePlan(rows,task,preview).preview,true)
assert.equal(line(task),read(taskPath))
assert.equal(line(plan),read(planPath))
assert.equal(line(preview),read(previewPath))
const at=t=>specialize(rows,name,[t]).formula
const [,a,b]=at(1),eq=['=',0,0],pin=p=>['pa',p,'?']
const subst=(terms,path)=>({name,terms,path})
const root=subst([1],[])
const re=(goal,steps=[root],proof)=>rewritePlan(rows,pin(goal),
  proof===undefined?{steps}:{steps,proof})
assert.deepEqual(re(a).obligation,b)
assert.deepEqual(re(b).obligation,a)
assert.deepEqual(re(a,[root,root]).obligation,a)
assert.throws(()=>re(eq),/Neither side/)
assert.throws(()=>re(a,[]),/1 to 32/)
assert.throws(()=>re(a,Array(33).fill(root)),/1 to 32/)
assert.throws(()=>re(a,[{name,path:Array(65).fill(1)}]),/64 formula/)
assert.throws(()=>re(a,[{name,path:[0]}]),/formula edges/)
assert.throws(()=>re(a,[{...root,terms:null}]),/array of terms/)
assert.throws(()=>re(a,[{...root,terms:[['v',0]]}]),/outside this occurrence/)
assert.throws(()=>re(a,[{name,path:[]}]),/unconditional iff/)
assert.throws(()=>re(a,[{...root,terms:[256]}]),/number terms/)
assert.throws(()=>re(a,[{...root,terms:[1,1]}]),/Too many/)
assert.throws(()=>re(a,[{...root,source:'out'}]))
assert.throws(()=>re(a,[{...root,name:'unused'}]),/Unknown PA lemma/)
assert.throws(()=>re(a,[{path:[],name:'matrix_selector'}]),/unconditional iff/)
assert.throws(()=>re(eq,[subst([1],[1])]),/Path must follow/)
assert.throws(()=>re('bot',[subst([1],[1])]),/formula leaf/)
assert.throws(()=>re(a,[root],{}))
assert.throws(()=>re(a,[root],['library',[]]))
assert.throws(()=>rewritePlan(rows,task,{...plan,goal:eq}))
assert.throws(()=>rewritePlan(rows,['aca0',task[1],'?'],plan))
assert.throws(()=>rewritePlan(rows,solved.draft,plan))
assert.throws(()=>rewritePlan(rows,task,{steps:[{...step,terms:[['v',2]]}]}),/outside this occurrence/)
assert.throws(()=>rewritePlan(rows,task,{steps:[{...step,terms:[['v',0]]}]}),/Neither side/)
let wide=a
for(let i=0;i<19;i++)wide=['iff',wide,eq]
assert.throws(()=>re(wide,[subst([1],Array(19).fill(1))]),/size limit/)
const identity=['intro','hyp'],both=['both',identity,identity]
const probe=async(check,p,steps,proof)=>{
  const {draft}=re(p,steps,proof)
  const candidate=link(rows,pin(p),draft)
  const r=await check(candidate)
  assert.ok(r.ok&&r.theory==='pa',line(r).slice(0,500))
  return candidate
}
await trialSession(async check=>{
  const r=await check(link(rows,task,solved.draft))
  assert.ok(r.ok&&r.theory==='pa')
  const bad=structuredClone(solved.draft)
  bad[2][2]='?'
  assert.equal((await check(link(rows,task,bad))).ok,false)
  for(const [l,r] of [[a,b],[b,a]]){
    for(const [op,pf] of [['imp',identity],['iff',both]]){
      for(const i of [1,2])await probe(check,[op,l,r],[subst([1],[i])],pf)
    }
    for(const i of [1,2]){
      const f=['and',l,r],out=['and',i===1?r:l,i===1?r:l]
      await probe(check,['imp',f,out],[subst([1],[1,i])],identity)
    }
    await probe(check,['imp',['not',l],['not',r]],[subst([1],[1,1])],identity)
    await probe(check,['imp',l,l],[subst([1],[1]),subst([1],[2])],identity)
    await probe(check,['imp',l,l],[subst([1],[1]),subst([1],[1])],identity)
    await probe(check,['imp',l,r],[subst([1],[2])],['library',[['id',eq,'rfl']],identity])
  }
  const v=['v',1],t=['+',v,['v',0]],eqv=at(t)
  const outer=body=>['all',['ex',body]]
  // Include an outlying parameter on the other side of the binary node.
  const q=side=>outer(['and',eqv[side],['=',0,v]])
  await probe(check,['imp',q(1),q(2)],[subst([t],[1,1,1,1])],identity)
  await probe(check,['imp',q(1),q(2)],[subst([t],[2,1,1,1])],identity)
})

mkdirSync(here('.work'),{recursive:true})
const tmp=mkdtempSync(here('.work','rewrite-')),dir=join(tmp,'Result')
const runPlan=(args,status=0)=>run(process.execPath,['peanlib.mjs','rewrite',taskPath,...args],{status})
const info=JSON.parse(runPlan([previewPath]))
assert.ok(info.ok&&!info.kernel&&!info.standalone&&info.status==='preview')
assert.deepEqual(info.obligation,solved.obligation)
assert.deepEqual(info.draft,rewritePlan(rows,task,preview).draft)
runPlan([previewPath,dir],2)
assert.ok(!existsSync(dir))
const report=JSON.parse(runPlan([planPath,dir]))
assert.ok(report.ok&&report.kernel&&report.standalone&&report.status==='verified')
assert.equal(report.inputTheory,'pa')
assert.equal(report.theory,'pa')
assert.equal(report.sha256.task,sha(read(taskPath)))
assert.deepEqual(report.obligation,solved.obligation)
const saved=n=>readFileSync(join(dir,n),'utf8')
assert.equal(saved('task.json'),read(taskPath))
assert.equal(saved('plan.json'),read(planPath))
assert.equal(saved('draft.json'),line(solved.draft))
assert.equal(saved('proof.json'),line(link(rows,task,solved.draft)))
assert.equal(run('lean',['Replay.lean'],{cwd:dir,env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}}),
  JSON.parse(saved('evidence.json')).standalone)
assert.equal(JSON.parse(cli(['check',join(dir,'proof.json'),here('examples/eleven.task.json')],1)).error,'task_mismatch')
console.log('Equivalence rewrites, binders, both directions, rejection, pin and standalone PA replay passed.')
