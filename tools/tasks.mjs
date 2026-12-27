// Initialize once. Later runs can only change the proof field, even if a
// generator has accidentally been edited to prove an easier proposition.
import {existsSync,readdirSync,mkdtempSync,rmSync,writeFileSync,mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {join} from 'node:path'
import {here,json,line,save,trialSession,cli,artifactStorage,readArtifactBytes} from './environment.mjs'
import {request} from './proofs.mjs'
const [mode,...ids]=process.argv.slice(2)
assert.ok(['init','build','check'].includes(mode),'Expected init|build|check [ids...]')
if(mode==='init')assert.ok(ids.length,'Supply the new theorem names')
const names=ids.length?ids:readdirSync(here('tasks')).filter(n=>n.endsWith('.json')).map(n=>n.slice(0,-5))
if(mode==='init'){
  for(const id of names){
    assert.match(id,/^[a-z][a-z0-9_]*$/)
    const [m,F]=request(id),task='tasks/'+id+'.json'
    assert.equal(m,'pa')
    if(!existsSync(here(task)))save(task,line([m,F,'?']))
    assert.deepEqual(json(task),[m,F,'?'],id+' would change the task')
  }
}
await trialSession(async check=>{
  for(const id of names){
    assert.match(id,/^[a-z][a-z0-9_]*$/)
    const task='tasks/'+id+'.json', proof='proofs/'+id+'.json'
    const [m,F,d]=request(id)
    assert.equal(m,'pa',id+' must use PA')
    const pinned=json(task)
    assert.deepEqual([m,F,'?'],pinned,id+' would change the task')
    const submission=structuredClone(pinned)
    submission[2]=d
    const r=await check(submission)
    assert.ok(r.ok&&r.theory===m&&!r.issues.length,JSON.stringify(r.issues?.slice(0,1)))
    if(mode!=='check'&&!artifactStorage.entry(proof))save(proof,line(submission))
    assert.deepEqual(json(proof),submission,id+' stale generated proof')
    let tmp=null;let result
    try{
      const stored=artifactStorage.entry(proof)
      if(stored){mkdirSync(here('.work'),{recursive:true});tmp=mkdtempSync(here('.work','tasks-proof-'));const raw=readArtifactBytes(proof,json('evidence/'+id+'.json').sha256.proof);writeFileSync(join(tmp,'proof.json'),raw,{flag:'wx',mode:0o600})}
      result=JSON.parse(cli(['check',tmp?join(tmp,'proof.json'):here(proof),here(task)]))
    }finally{if(tmp)rmSync(tmp,{recursive:true,force:true})}
    assert.ok(result.ok&&result.theory===pinned[0])
    console.log(id,result.theory,'pinned',r.imports.length,'imports')
  }
})
