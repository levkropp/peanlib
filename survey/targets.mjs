import assert from 'node:assert/strict'
import {existsSync,writeFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {resolve} from 'node:path'
import {here,read,json,save,sha,line,trialSession} from '../tools/environment.mjs'
import {paths} from '../tools/records.mjs'
import {loadCatalog} from './catalog.mjs'
import {translation} from './translate.mjs'

export function targets(catalog=loadCatalog()){
  const rows=[]
  for(const x of catalog.candidates.values()){
    const {task,requires}=translation(x.ast)
    rows.push({...x,task,requires,sha256:sha(line(task))})
  }
  rows.sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0)
  return new Map(rows.map(x=>[x.name,x]))
}
export function checkTargets(all,write=false){
  const table=[...all.values()].map(({name,sha256,requires})=>[name,sha256,requires])
  const src='[\n'+table.map(row=>JSON.stringify(row)).join(',\n')+'\n]\n'
  if(write)save('sources/targets.json',src)
  assert.equal(read('sources/targets.json'),src,'Target inventory changed')
}
export function mappings(all){
  const used=new Set(),mapping=new Map()
  for(const [name,id] of json('sources/ports.json')){
    assert.ok(all.has(name),'Unknown Mathlib source '+name)
    paths(id)
    assert.ok(!mapping.has(name)&&!used.has(id),'Duplicate Mathlib name or proof id')
    mapping.set(name,id)
    used.add(id)
  }
  return mapping
}
// PA results for translated targets whose original Lean types have not
// passed the exact comparison. No member of this table earns source credit.
export function counterparts(all){
  const exact=mappings(all),taken=new Set(exact.values()),counter=new Map()
  for(const row of json('sources/counterparts.json')){
    assert.ok(Array.isArray(row)&&row.length===2,'Malformed arithmetic counterpart')
    const [name,id]=row
    assert.ok(all.has(name)&&!exact.has(name)&&!counter.has(name),'Unknown or repeated counterpart '+name)
    paths(id)
    assert.ok(!taken.has(id),'Duplicate Peanlib ID '+id)
    taken.add(id)
    counter.set(name,id)
  }
  return counter
}
export function materialize(all){
  for(const [name,id] of [...mappings(all),...counterparts(all)]){
    const {task}=paths(id)
    const pinned=line(all.get(name).task)
    if(!existsSync(here(task)))writeFileSync(here(task),pinned,{flag:'wx'})
    assert.equal(read(task),pinned,'Cannot replace a pinned goal for '+id)
  }
}
export async function screen(all){
  await trialSession(async check=>{
    for(const {name,task} of all.values()){
      const r=await check(task)
      assert.equal(r.ok,false,name)
      assert.equal(r.theory,'pa',name)
      assert.equal(r.issues.length,1,name)
      assert.equal(r.issues[0].reason,'hole',name)
      assert.deepEqual(r.issues[0].path,[2],name)
    }
  })
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const args=process.argv.slice(2)
  assert.ok(args.every(f=>['--write','--pin','--screen'].includes(f)))
  const all=targets()
  if(args.includes('--write')||args.includes('--screen'))await screen(all)
  checkTargets(all,args.includes('--write'))
  if(args.includes('--pin'))materialize(all)
  console.log(all.size,'arithmetic targets,',mappings(all).size,'source matches proposed,',counterparts(all).size,'PA counterparts')
}
