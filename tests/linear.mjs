import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,unlinkSync,rmdirSync,existsSync,writeFileSync} from 'node:fs'
import {join,relative} from 'node:path'
import {linearScript} from '../tools/linear.mjs'
import {pinTask} from '../tools/validate.mjs'
import {trialSession,here,read,json,sha,line,run} from '../tools/environment.mjs'
import {request} from '../tools/proofs.mjs'
import {link,refreshLibrary} from '../tools/library.mjs'
import {conclusions,expectedLog} from '../tools/records.mjs'

const {rows}=refreshLibrary()
const x=['v',1],y=['v',0]
const box=p=>['all',['all',p]]
const prove=[
  ['=',0,0],['le',5,6],['lt',1,['s',1]],
  box(['imp',['=',x,y],['=',y,x]]),
  box(['imp',['=',x,['+',y,1]],['lt',y,x]]),
  box(['imp',['lt',x,y],['imp',['le',y,x],'bot']]),
  box(['imp',['le',['*',2,x],['*',2,y]],['le',x,y]]),
  box(['=', ['*',x,['+',1,2]],['+',x,['*',2,x]]]),
  box(['imp',['le',x,y],['imp',['le',y,x],['=',x,y]]]),
  box(['le',0,['+',x,y]]),
  box(['imp',['=',x,2],['imp',['=',3,x],'bot']]),
  box(['le',x,['+',x,y]]),
  box(['imp',['lt',x,['+',y,1]],['le',x,y]])
]
await trialSession(async check=>{
  for(const F of prove){
    const task=['pa',F,'?'],pin=line(task),candidate=linearScript(F)
    assert.equal(candidate.status,'candidate',JSON.stringify(F))
    const submission=link(rows,task,['pa',F,candidate.proof])
    const response=await check(submission)
    assert.equal(response.ok,true,JSON.stringify(F)+' '+response.error)
    assert.equal(response.theory,'pa')
    assert.equal(line(task),pin)
  }
})
// Rational elimination is incomplete for integer arithmetic. Even this
// true integer implication can miss, which must never count as a proof.
for(const F of ['bot',['=',1,0],['lt',2,2],box(['le',x,y]),
    ['all',['imp',['=',['*',2,y],1],'bot']]]){
  const miss=linearScript(F)
  assert.equal(miss.status,'not_found')
  assert.equal(miss.proof,undefined)
}
for(const F of [box(['=',x,['*',x,y]]),['ex',['=',y,0]],['le',x,0],['le',1,256],
    ['le',['+',1],2],['allS','bot'],['imp'],['=',1,1,1],['bot'],['le',['v',-1],2]]){
  assert.equal(linearScript(F).status,'unsupported',JSON.stringify(F))
}
for(const F of [Array(17).fill(0).reduce(p=>['all',p],['=',0,0]),
    box(['le',x,['*',255,['*',255,['*',255,x]]]])]){
  assert.equal(linearScript(F).status,'limit')
}
assert.throws(()=>pinTask(['aca0','bot','?']))
const task=json('examples/linear.task.json')
assert.deepEqual(task,json('tasks/ordnode_rotate_l_2.json'))
const draft=['pa',task[1],linearScript(task[1]).proof]
const linked=link(rows,task,draft)
assert.deepEqual(linked,request('ordnode_rotate_l_2'))
assert.throws(()=>link(rows,['pa','bot','?'],draft))
assert.throws(()=>link(rows,task,['aca0',task[1],draft[2]]))
mkdirSync(here('.work'),{recursive:true})
const base=mkdtempSync(here('.work','test-linear-')),dest=join(base,'new')
const paths=['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean',
  'arithmetic.json','Replay.olean','Wrong.lean'].map(name=>join(dest,name))
try{
  const report=JSON.parse(run(process.execPath,['peanlib.mjs','linear','examples/linear.task.json',dest]))
  assert.ok(report.ok&&report.kernel&&report.standalone)
  assert.equal(report.inputTheory,'pa')
  assert.equal(report.theory,'pa')
  assert.equal(report.sha256.task,sha(line(task)))
  assert.equal(report.sha256.proof,sha(line(linked)))
  const rel=paths.map(p=>relative(here(),p))
  assert.deepEqual(json(rel[0]),task)
  assert.deepEqual(json(rel[1]),linked)
  assert.equal(sha(read(rel[2])),report.sha256.replay)
  assert.deepEqual(json(rel[3]).sha256,report.sha256)
  const companion=report.arithmetic
  assert.deepEqual(companion.premises,[])
  assert.deepEqual(json(rel[5]),companion)
  assert.equal(sha(read(rel[4])),companion.sha256)
  assert.equal(report.ordinaryExportPremise,'∀ P : Prop, P ∨ ¬P')
  const env={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
  assert.equal(run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dest,env}),expectedLog(conclusions()))
  env.LEAN_PATH=dest
  assert.equal(run('lean',['Arithmetic.lean'],{cwd:dest,env}),expectedLog(companion.zeroAxiomDeclarations))
  const tampered=read(rel[4]).replace('(.lt (.var 1)', '(.le (.var 1)')
  assert.notEqual(tampered,read(rel[4]))
  writeFileSync(paths[7],tampered,{flag:'wx'})
  const log=run('lean',['Wrong.lean'],{cwd:dest,env,status:1})
  assert.match(log,/type mismatch|Type mismatch|rfl.+failed/)
}finally{
  for(const p of paths)if(existsSync(p))unlinkSync(p)
  if(existsSync(dest))rmdirSync(dest)
  rmdirSync(base)
}
const miss=JSON.parse(run(process.execPath,['peanlib.mjs','linear','-'],{input:line(['pa','bot','?']),status:1}))
assert.ok(!miss.ok&&!miss.kernel&&miss.status==='not_found')
console.log('Linear search, pins, negative cases, full CLI verification and standalone replay passed.')
