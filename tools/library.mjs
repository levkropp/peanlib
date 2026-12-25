// A portable Peanis local library. There is no trusted registration event.
// Linking copies the minimal dependency closure into the proof field.
import {readFileSync,existsSync,writeFileSync} from 'node:fs'
import {availableParallelism} from 'node:os'
import {resolve} from 'node:path'
import assert from 'node:assert/strict'
import {entries} from './proofs.mjs'
import {pinDraft,parse} from './validate.mjs'
import {refs} from './calculus.mjs'
import {definitions} from './definitions.mjs'
import {inventory,receipt,paths} from './records.mjs'
import {read,here,line,json,save,cli,trialSession,pin,sha,run} from './environment.mjs'

export function catalog(){
  const ids=inventory(),uses=new Map(),auditedPremises=new Map()
  for(const id of ids){
    const evidence=receipt(id)
    // Ephemeral metadata from this very audit, never a saved trust/cache
    // record. Snapshot generation need not re-read every full replay just
    // to recover its already checked ordinary-export premise.
    auditedPremises.set(id,evidence.ordinaryExportPremise)
    const [,,p]=json(paths(id).proof)
    const rows=p[0]==='library'?p[1]:[]
    for(const [k,F,D] of [...rows,[id,entries.get(id).formula,entries.get(id).script]]){
      const row=entries.get(k)
      assert.deepEqual([F,D],[row.formula,row.script])
      if(!uses.has(k))uses.set(k,[])
      uses.get(k).push(id)
    }
  }
  assert.deepEqual([...entries.keys()].sort(),ids,'Every local lemma needs its own pinned replay')
  const rows=[],names=[],previous=new Set()
  for(const [k,row] of entries){
    assert.ok(uses.get(k)?.includes(k),'Missing standalone task '+k)
    const depends=[...refs(row.script)]
    for(const dep of depends)if(entries.has(dep))assert.ok(previous.has(dep),'Forward or unchecked dependency '+dep)
    previous.add(k)
    const tuple=[k,row.formula,row.script]
    rows.push(tuple)
    const arguments_=[]
    let formula=row.formula,outer=row.goal
    while(formula[0]==='all'){
      const i=arguments_.length
      if(i<row.xs.length)arguments_.push(row.xs[i].name)
      else{
        assert.equal(outer.op,'all',k)
        arguments_.push(outer.x.name)
        outer=outer.args[0]
      }
      formula=formula[1]
    }
    names.push({name:k,parameters:arguments_,depends,checkedIn:uses.get(k),sha256:sha(line(tuple))})
  }
  return {rows,index:{theory:'pa',peanis:pin,names},auditedPremises}
}
export function refreshLibrary(write=false){
  const {rows,index,auditedPremises}=catalog()
  for(const [file,items] of [['pa.json',rows],['index.json',index],['formulas.json',{theory:'pa',peanis:pin,definitions}]]){
    const text=Array.isArray(items)?'[\n'+items.map(x=>JSON.stringify(x)).join(',\n')+'\n]\n':
      JSON.stringify(items,null,2)+'\n'
    if(write)save(file,text)
    assert.ok(existsSync(here(file))&&read(file)===text,'Regenerate '+file+' using node tools/library.mjs build')
  }
  return {rows,index,auditedPremises}
}

import {specialize,expand} from './specialize.mjs'
export {specialize}
export const formula=(name,terms)=>expand(definitions,name,terms)
export function link(rows,task,draft){
  pinDraft(task,draft)
  const d=draft[2]
  const custom=d[0]==='library'?d[1]:[],body=d[0]==='library'?d[2]:d
  if(d[0]==='library')assert.equal(d.length,3)
  const available=new Map(rows.map(row=>[row[0],row]))
  const linked=new Map(),pending=new Set()
  function include(name){
    if(linked.has(name)||!available.has(name))return
    assert.ok(!pending.has(name),'Library cycle '+name)
    pending.add(name)
    for(const dep of refs(available.get(name)[2]))include(dep)
    pending.delete(name)
    linked.set(name,available.get(name))
  }
  for(const row of custom){
    assert.ok(!available.has(row[0]),'Shadowing library name '+row[0])
    for(const k of refs(row[2]))include(k)
  }
  for(const k of refs(body))include(k)
  const result=structuredClone(task)
  result[2]=linked.size?['library',[...linked.values(),...custom],body]:d
  return result
}

function auditChunks(rows,jobs){
  if(jobs===1||rows.length<2)return [rows]
  const count=Math.min(rows.length,Math.max(jobs,Math.round(jobs*1.5)))
  const by=new Map(rows.map(row=>[row[0],row]))
  const chunks=[]
  for(let i=0;i<count;i++){
    const lo=Math.floor(i*rows.length/count),hi=Math.floor((i+1)*rows.length/count)
    if(lo>=hi)continue
    const keep=new Set()
    const include=name=>{
      if(keep.has(name)||!by.has(name))return
      keep.add(name)
      for(const dep of refs(by.get(name)[2]))include(dep)
    }
    for(let j=lo;j<hi;j++)include(rows[j][0])
    chunks.push(rows.filter(([name])=>keep.has(name)))
  }
  return chunks.sort((a,b)=>b.length-a.length)
}
export async function auditLibrary(rows,jobs=Math.max(1,Math.min(16,availableParallelism()))){
  assert.ok(Number.isSafeInteger(jobs)&&jobs>=1&&jobs<=16,'Use audit jobs 1..16')
  const chunks=auditChunks(rows,jobs)
  let next=0,failure
  async function worker(){
    await trialSession(async check=>{
      while(!failure){
        const chunk=chunks[next++]
        if(!chunk)break
        try{
          // The checker must inspect even unused declarations.
          const request=['pa',['=',0,0],['library',chunk,'rfl']]
          const r=await check(request)
          assert.ok(r.ok&&r.theory==='pa'&&!r.issues.length)
          for(const [name] of chunk)assert.ok(r.imports.includes(name),name)
          const broken=structuredClone(request)
          broken[2][1].at(-1)[2]='?'
          assert.equal((await check(broken)).ok,false)
        }catch(e){failure??=e;throw e}
      }
    })
  }
  const workers=Array.from({length:Math.min(jobs,chunks.length)},worker)
  const results=await Promise.allSettled(workers)
  const stopped=results.find(r=>r.status==='rejected')
  if(stopped)throw failure??stopped.reason
}
function input(file){return parse(readFileSync(resolve(file),'utf8'))}
if(process.argv[1]?.replaceAll('\\','/').endsWith('/tools/library.mjs')){
  const [action='list',arg='',more='[]',output]=process.argv.slice(2)
  const {rows,index}=refreshLibrary(action==='build')
  let result
  switch(action){
    case 'build':case 'check':
      await auditLibrary(rows)
      // A successful canonical library build also refreshes the deduplicated
      // coverage and public docs. The read-only check command never writes.
      if(action==='build')run(process.execPath,['tools/progress.mjs','--write'])
      result={ok:true,checked:rows.length,theory:'pa'}
      break
    case 'predicates':
      result=definitions.map(({name,parameters})=>({name,parameters}))
      break
    case 'formula':
      result=formula(arg,parse(more))
      break
    case 'list':
      result=index.names.filter(x=>x.name.includes(arg)||x.checkedIn.some(k=>k.includes(arg)))
      break
    case 'show':
      result=rows.find(x=>x[0]===arg)
      assert.ok(result,'Unknown lemma '+arg)
      break
    case 'specialize':
      result=specialize(rows,arg,parse(more))
      break
    case 'link':{
      const submission=link(rows,input(arg),input(more))
      await trialSession(async check=>{
        const r=await check(submission)
        if(!r.ok)throw Error(JSON.stringify(r))
      })
      if(!output){result=submission;break}
      const out=resolve(output)
      assert.ok(!existsSync(out),'Refusing to overwrite any input or previous result')
      writeFileSync(out,line(submission),{flag:'wx'})
      const report=JSON.parse(cli(['check',out,resolve(arg)]))
      assert.ok(report.ok&&report.theory==='pa')
      result={ok:true,theory:'pa',file:output,kernel:false}
      break
    }
    default:throw Error('Use predicates | formula NAME TERMS | list [query] | show NAME | specialize NAME TERMS | link TASK DRAFT [OUTPUT] | check | build')
  }
  process.stdout.write(line(result))
}
