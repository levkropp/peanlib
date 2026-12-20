// Read dependencies of constants used by each *type*. No Mathlib proof
// body is used to solve the corresponding PA task. This diagnostic cannot
// supply a certificate or alter the exact comparison ledger.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {read,save,sha,run,json} from '../tools/environment.mjs'
import {leanPin} from '../tools/records.mjs'
import {checkout,environment} from './workspace.mjs'
import {revision} from './catalog.mjs'
import {targets,checkTargets} from './targets.mjs'
import {sourceName} from './bridges.mjs'

const file='sources/type-dependencies.json'
export function codeForTypes(all){
  const imports=[...new Set([...all.values()].map(t=>'Mathlib.'+t.path.replaceAll('/','.')))].sort()
  const rows=[...all.keys()].map(n=>'    ('+JSON.stringify(n)+', '+sourceName(n)+')')
  return `${imports.map(m=>'import '+m).join('\n')}
import Lean.Util.CollectAxioms

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
open Lean in
run_cmd do
  let rows : Array (String × Name) := #[
${rows.join(',\n')}]
  let mut cache : NameMap (Array Name) := {}
  for (label,name) in rows do
    let some (.thmInfo t) := (← getEnv).find? name | throwError "not a theorem: {name}"
    let mut found : Array String := #[]
    for c in t.type.getUsedConstants do
      let deps ← match cache.find? c with
        | some deps => pure deps
        | none => collectAxioms c
      cache := cache.insert c deps
      for a in deps do
        unless found.contains a.toString do found := found.push a.toString
    IO.println ((toJson (label,found)).compress)
`
}

function record(all,rows){
  assert.equal(rows.length,all.size)
  const names=[...all.keys()]
  const types=rows.map((row,i)=>{
    assert.ok(Array.isArray(row)&&row.length===2&&row[0]===names[i],'Missing or reordered type audit')
    const [n,deps]=row
    assert.ok(Array.isArray(deps)&&deps.every(a=>typeof a==='string'&&a.length>0))
    assert.equal(new Set(deps).size,deps.length)
    return [n,[...deps].sort()]
  })
  return {revision,source:sha(codeForTypes(all)),types}
}
function encode(r){
  return '{\n  "revision": '+JSON.stringify(r.revision)+',\n  "source": '+JSON.stringify(r.source)+
    ',\n  "types": [\n'+r.types.map(row=>'    '+JSON.stringify(row)).join(',\n')+'\n  ]\n}\n'
}
export function typeDependencies(all){
  const r=record(all,json(file).types)
  assert.ok(read(file)===encode(r),'Stale Mathlib type diagnostic')
  return new Map(r.types)
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const flags=process.argv.slice(2)
  assert.ok(flags.every(f=>['--write','--lean-path'].includes(f)))
  leanPin()
  const all=targets(),path='.work/ReadTypes.lean'
  checkTargets(all)
  const env=environment(checkout(),flags.includes('--lean-path'))
  save(path,codeForTypes(all))
  const log=run('lean',[path],{env})
  save('.work/ReadTypes.log',log)
  const r=record(all,log.trimEnd().split('\n').map(JSON.parse))
  if(flags.includes('--write'))save(file,encode(r))
  assert.ok(read(file)===encode(r),'A different dependency list was recorded')
  const withDeps=r.types.filter(([,deps])=>deps.length)
  console.log('Inspected',r.types.length,'Mathlib theorem types.',
    withDeps.length,'contain constants with axiom dependencies.')
}
