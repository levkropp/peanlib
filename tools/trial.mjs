import assert from 'node:assert/strict'
import {trialSession,save,line,json} from './environment.mjs'
import {entries,request} from './proofs.mjs'
const wanted=process.argv.slice(2)
const names=wanted.length?wanted:[...entries.keys()]
let bad=0
await trialSession(async check=>{
  for(const id of names){
    assert.match(id,/^[a-z][a-z0-9_]*$/)
    const proof=request(id)
    assert.deepEqual(json('tasks/'+id+'.json'),['pa',proof[1],'?'],id+' mismatched task')
    const res=await check(proof)
    if(!res.ok){
      const path=res.issues?.[0]?.path
      const focus=path?.reduce((x,k)=>x[k],proof)
      save('.work/failed-'+id+'.json',line({proof,res,focus}))
      console.log('FAIL',id,res.error||res.issues?.length)
      for(const issue of res.issues?.slice(0,3)??[]){
        console.log(issue.reason,JSON.stringify(issue.path),JSON.stringify(issue.goal).slice(0,390))
        if(issue.claim)console.log('claim',JSON.stringify(issue.claim).slice(0,390))
      }
      console.log('focus',JSON.stringify(focus)?.slice(0,280))
      bad++
      if(!wanted.length)break
    }else console.log('ok',id,res.imports.length)
  }
})
if(bad)process.exitCode=1
