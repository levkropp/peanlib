// Diagnostic only: find exact syntactic or same-footprint definitional aliases
// of already ported source theorem types. Never updates any proof or ledger.
import assert from 'node:assert/strict'
import {createReadStream,existsSync} from 'node:fs'
import {createInterface} from 'node:readline'
import {json,save,pretty,run,sha} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import {sourceName} from './bridges.mjs'
import {leanPin} from '../tools/records.mjs'

const cat=loadCatalog(), ledger=json('sources/scope-evidence.json')
assert.equal(ledger.mathlibRevision,cat.manifest.revision)
const covered=new Set([...json('sources/ports.json').map(x=>x[0]),...ledger.entries.filter(x=>x.sourceKind==='theorem'&&x.paCertificate?.exact_import).map(x=>x.source)])
const indexed=new Map(),ambiguous=new Set()
for(const f of cat.files.values())for(const [n,,k] of f.decls)if(k==='t'){
  if(indexed.has(n))ambiguous.add(n)
  indexed.set(n,f.path)
}
for(const n of ambiguous)indexed.delete(n)
const rows=[...covered].map(n=>'  ('+JSON.stringify(n)+', '+sourceName(n)+')').join(',\n')
const alphaCode=`import Mathlib
open Lean in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  let rows : Array (String × Name) := #[\n${rows}\n]
  let env ← getEnv
  let mut typemap : Std.HashMap Expr (Array String) := {}
  for (label,name) in rows do
    let some (.thmInfo t) := env.find? name | throwError "Missing covered source {name}"
    typemap := typemap.insert t.type ((typemap.getD t.type #[]).push label)
  for mod in env.header.modules, data in env.header.moduleData do
    unless Name.isPrefixOf \x60Mathlib mod.module do continue
    for d in data.constants do
      match d with
      | .thmInfo t =>
        if let some hits := typemap[t.type]? then
          IO.println (toJson (d.name.toString,hits)).compress
      | _ => pure ()
`
leanPin()
const env=environment(checkout(),false)
function execute(label,code){const p='.work/SourceSimilarity-'+label;save(p+'.lean',code);const log=run('lean',[p+'.lean'],{env});save(p+'.log',log);return log.trim().split('\n').filter(Boolean).map(JSON.parse)}
const alpha=execute('Alpha',alphaCode),alphaAliases=alpha.filter(([n])=>indexed.has(n)&&!covered.has(n))
const report={schemaVersion:1,mathlibRevision:cat.manifest.revision,leanVersion:ledger.leanVersion,coveredSourceCount:covered.size,coveredSourceListSHA256:sha([...covered].sort().join('\n')),alphaEnvironmentMatches:alpha.length,alphaCandidates:alphaAliases,footprintProbe:null,note:'Candidates and failed comparisons are diagnostics only; this does not prove, disprove or count any additional source theorem.'}
const footprints='.work/scope-footprints.ndjson'
if(existsSync(footprints)){
  const index=new Map(),iterate=()=>createInterface({input:createReadStream(footprints),crlfDelay:Infinity})
  for await(const line of iterate())for(const [n,k,foot]of JSON.parse(line)[1])if(k==='theorem'&&covered.has(n)){
    const key=JSON.stringify(foot);index.set(key,[...(index.get(key)??[]),n])
  }
  const candidates=[]
  for await(const line of iterate())for(const [n,k,foot]of JSON.parse(line)[1])if(k==='theorem'&&indexed.has(n)&&!covered.has(n)){
    const prior=index.get(JSON.stringify(foot));if(prior)candidates.push([n,prior])
  }
  const pairs=candidates.flatMap(([a,bs])=>bs.map(b=>[a,b]))
  const selected=new Set(pairs.flat())
  const imports=[...new Set([...selected].map(n=>indexed.get(n)))].filter(Boolean).map(p=>'import Mathlib.'+p.replaceAll('/','.')).sort().join('\n')
  const code=`${imports}
open Lean in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  let rows : Array (Name × Name) := #[${pairs.map(([a,b])=>'('+sourceName(a)+', '+sourceName(b)+')').join(',\n')}]
  let env ← getEnv
  for (a,b) in rows do
    let some (.thmInfo x) := env.find? a | throwError "Missing {a}"
    let some (.thmInfo y) := env.find? b | throwError "Missing {b}"
    let same := match Kernel.isDefEq env {} x.type y.type with
    | .ok true => true
    | _ => false
    IO.println (toJson (a.toString,b.toString,same)).compress
`
  const checks=pairs.length?execute('Defeq',code):[]
  assert.equal(checks.length,pairs.length)
  report.footprintProbe={scope:'identical constant/domain footprints only; not an exhaustive definitional search',candidateSlots:candidates.length,testedPairs:checks.length,kernelDefeqCandidates:checks.filter(x=>x[2])}
}
save('.work/SourceSimilarity.json',pretty(report));console.log(JSON.stringify(report,null,2))
