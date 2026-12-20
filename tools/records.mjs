import {readdirSync,existsSync} from 'node:fs'
import assert from 'node:assert/strict'
import {exportPremise} from './premise.mjs'
import {here,read,json,line,pretty,sha,pin,run} from './environment.mjs'

export const names=(dir='tasks',ext='.json')=>readdirSync(here(dir)).filter(x=>x.endsWith(ext)).map(x=>x.slice(0,-ext.length)).sort()
export function paths(id){
  assert.match(id,/^[a-z][a-z0-9_]*$/)
  return {task:'tasks/'+id+'.json',proof:'proofs/'+id+'.json',evidence:'evidence/'+id+'.json',
    replay:'replays/'+id+'.lean'}
}
export {checkerPin} from './environment.mjs'
export const standaloneSource=raw=>raw+'\n'+read('tools/PA.lean.inc')
export function leanPin(){
  assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.33.1')
  assert.match(run('lean',['--version']),/^Lean \(version 4\.33\.1,/)
}
export function inventory(){
  const ids=names()
  for(const folder of ['proofs','evidence','replays']){
    assert.deepEqual(names(folder,folder==='replays'?'.lean':'.json'),ids,'Missing or extra files in '+folder)
  }

  return ids
}
export function readPair(id){
  const {task,proof}=paths(id),original=json(task),submission=json(proof)
  assert.deepEqual(original,['pa',submission[1],'?'],id+' has a mismatched task')
  assert.equal(submission.length,3)
  assert.equal(submission[0],'pa')
  assert.equal(read(task),line(original))
  assert.equal(read(proof),line(submission))
  return submission
}
export function conclusions(){
  return ['Replay.exportedNegative','Replay.exported','Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent']
}
export const expectedLog=theorems=>theorems.map(n=>"'"+n+"' does not depend on any axioms\n").join('')
export function auditReplay(id,raw,src,verification,log){
  const declarations=conclusions()
  if(/^theorem errorBound :$/m.test(raw))declarations.unshift('Replay.errorBound')
  assert.equal(src,standaloneSource(raw),id+' stale standalone source')
  assert.deepEqual(src.match(/^import .+$/gm),['import Lean.Elab.Command','import Lean.Util.CollectAxioms'])
  assert.doesNotMatch(src,/\b(?:sorry|admit|native_decide|Classical\.choice)\b|^\s*axiom\s/m)
  const ordinaryExportPremise=exportPremise(raw)
  const {checked,ok,kernel,stdout,stderr}=verification
  assert.equal(ok,true)
  assert.equal(kernel,true)
  assert.equal(checked.ok,true)
  assert.deepEqual(checked.issues,[])
  assert.equal(checked.theory,'pa')
  assert.ok(Array.isArray(checked.goal)&&Array.isArray(checked.imports))
  assert.equal(stderr,'')
  assert.equal(stdout.replaceAll('\r\n','\n'),expectedLog(declarations.slice(0,-4)))
  assert.equal(log,expectedLog(declarations))
  return {zeroAxiomDeclarations:declarations,ordinaryExportPremise}
}
export function reportReplay(id,task,proof,raw,src,verification,log){
  const {zeroAxiomDeclarations:declarations,ordinaryExportPremise}=auditReplay(id,raw,src,verification,log)
  const {stdout}=verification
  return {id,peanis:pin,lean:'4.33.1',theory:'pa',sha256:{
    task:sha(task),proof:sha(proof),emit:sha(raw),replay:sha(src)},
    zeroAxiomDeclarations:declarations,ordinaryExportPremise,
    standalone:log,verification:{...verification,stdout:stdout.replaceAll('\r\n','\n')}}
}
export function inspect(id,raw,src,verification,log){
  const {task,proof}=paths(id)
  readPair(id)
  return reportReplay(id,read(task),read(proof),raw,src,verification,log)
}
export function serialize(report){
  const {verification,...meta}=report
  return pretty(meta).trimEnd().slice(0,-2)+',\n  "verification": '+JSON.stringify(verification)+'\n}\n'
}
// Offline consistency of the displayed evidence. Only verify.mjs runs Lean.
export function receipt(id){
  const {evidence,replay}=paths(id),r=json(evidence),src=read(replay)
  const end='\nend Replay\n',pos=src.indexOf(end)
  assert.ok(pos>0,'Missing replay terminator')
  const raw=src.slice(0,pos+end.length)
  const fresh=inspect(id,raw,src,r.verification,r.standalone)
  assert.equal(serialize(fresh),read(evidence),id+' stale evidence')
  return fresh
}
