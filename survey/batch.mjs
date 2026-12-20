// Independent PA theorems can be checked in separate Lean processes.
// File contents and the evidence hashes are independent of worker count.
import assert from 'node:assert/strict'
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {root,here,save,sha} from '../tools/environment.mjs'
import {conclusions,expectedLog} from '../tools/records.mjs'

const block=r=>r.cert+'\n'+r.code
const audit=group=>expectedLog(group.flatMap(({id})=>
  conclusions().map(n=>n.replace(/^Replay\./,'Peanlib.Checked.'+id+'.'))))

export function partition(pure,rows,support){
  assert.ok(rows.length)
  const body=rows.map(block).join('\n')
  assert.ok(pure.endsWith(body),'Unexpected combined comparison source')
  const shared={name:'PeanlibShared',source:pure.slice(0,-body.length),group:support}
  // Round-robin keeps the expensive recurrences spread over several
  // processes. All groups import only the same audited base.
  const n=Math.min(32,rows.length)
  const parts=Array.from({length:n},(_,i)=>{
    const group=rows.filter((_,j)=>j%n===i)
    const source='import PeanlibShared\n'+group.map(block).join('\n')
    return {name:'PeanlibPorts'+String(i).padStart(2,'0'),source,group}
  })
  const combined={name:'PeanlibPure',source:parts.map(p=>'import '+p.name+'\n').join(''),group:[]}
  const modules=[shared,...parts,combined].map(({name,source})=>[name,sha(source)])
  return {shared,parts,combined,modules}
}

export function savePlan(stage,plan){
  for(const {name,source} of [plan.shared,...plan.parts,plan.combined])save(stage+name+'.lean',source)
}

const execute=promisify(execFile)
async function check(stage,item,first=false){
  const path=stage+item.name
  const env={...process.env,LEAN_PATH:first?'':here(stage),LEAN_SRC_PATH:''}
  let result
  try{
    result=await execute('lean',['--root='+stage,'-o',path+'.olean',path+'.lean'],
      {cwd:root,env,encoding:'utf8',timeout:7200000,windowsHide:true,maxBuffer:256<<20})
  }catch(e){
    save(path+'.log',(e.stdout??'')+(e.stderr??''))
    throw Error('Lean rejected '+path+'.lean. See '+path+'.log. '+e.message.slice(0,400))
  }
  assert.equal(result.stderr,'')
  const log=result.stdout.replaceAll('\r\n','\n')
  save(path+'.log',log)
  const line=/^Checked [1-9][0-9]* comparison lemmas with zero axioms\.\n/
  if(first)assert.match(log,line)
  assert.equal(first?log.replace(line,''):log,audit(item.group),'Incomplete axiom audit in '+path)
  return log
}

export async function checkPlan(stage,plan,jobs){
  assert.ok(Number.isSafeInteger(jobs)&&jobs>=1&&jobs<=16,'PEANLIB_JOBS must be 1 through 16')
  const {shared,parts,combined}=plan
  const before=await check(stage,shared,true)
  const results=[]
  let at=0,failed=false,done=0
  async function worker(){
    while(!failed&&at<parts.length){
      const i=at++
      try{
        results[i]=await check(stage,parts[i])
        console.log('Verified',++done,'of',parts.length,'groups ·',parts[i].name)
      }catch(e){failed=true;throw e}
    }
  }
  const all=await Promise.allSettled(Array.from({length:Math.min(jobs,parts.length)},worker))
  const stop=all.find(r=>r.status==='rejected')
  if(stop)throw stop.reason
  assert.equal(done,parts.length)
  // Import the complete set in a fresh process before running Mathlib.
  const joined=await check(stage,combined)
  return before+results.join('')+joined
}
