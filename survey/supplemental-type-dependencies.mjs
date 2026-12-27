import {readScopeSnapshot,scopePath} from '../tools/scope-ledger-storage.mjs'
import {root as scopeRoot} from '../tools/environment.mjs'
// Independent release gate for the original Mathlib theorem type dependencies
// of supplementary exact ports. This examines types, not source proof bodies;
// it cannot establish PA acceptance, supply a proof or award coverage.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {readFileSync} from 'node:fs'
import {json,save,sha,pretty,run} from '../tools/environment.mjs'
import {leanPin} from '../tools/records.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import {codeForTypes} from './type-dependencies.mjs'

function dependencyNames(xs,label){
 assert.ok(Array.isArray(xs)&&xs.every(x=>typeof x==='string'&&x.trim()===x&&x.length>0),label+' must be an array of axiom names')
 assert.equal(new Set(xs).size,xs.length,label+' contains duplicate dependencies')
 return [...xs].sort()
}
// Legacy raw records may omit explicit [] only if an actual pinned Lean scan
// establishes that the original source type has no axiom-bearing dependencies.
// For new rollout cohorts require explicit lists in BOTH metadata positions.
export function checkAuditedSourceType(entry,found,{requireExplicit=false}={}){
 const name=entry.source,e=entry.paCertificate?.exact_import
 assert.ok(entry.sourceKind==='theorem'&&e,name+' is not supplementary exact evidence')
 const actual=dependencyNames(found,name+' audited raw type dependencies')
 if(requireExplicit){
  assert.ok(Object.hasOwn(entry,'mathlibTypeAxioms'),name+' missing explicit entry source type dependencies')
  assert.ok(Object.hasOwn(e,'source_type_axioms'),name+' missing explicit exact source type dependencies')
 }
 const declared=dependencyNames(entry.mathlibTypeAxioms===undefined?[]:entry.mathlibTypeAxioms,name+' reported original type dependencies')
 const exactDeclared=dependencyNames(e.source_type_axioms===undefined?[]:e.source_type_axioms,name+' reported exact original type dependencies')
 assert.deepEqual(declared,actual,name+' reported raw source type dependency mismatch')
 assert.deepEqual(exactDeclared,actual,name+' exact metadata source type dependency mismatch')
 if(actual.length){
  assert.equal(entry.normalized,true,name+' raw type dependencies require normalized evidence')
  assert.equal(e.normalized,true,name+' raw type dependencies require normalized exact evidence')
  assert.equal(e.fresh_check_kind,'kernel_defeq_typed_let',name+' raw type dependencies require typed-let fresh check')
 }else{
  assert.ok(entry.normalized!==true&&e.normalized!==true,name+' normalized dependency-bearing mode mislabels a dependency-free raw type')
 }
 return actual
}
export function selectedSupplementalTypes(catalog,ledger,names=[]){
 assert.equal(ledger.mathlibRevision,catalog.manifest.revision,'Supplemental ledger is not pinned to this Mathlib revision')
 assert.equal(ledger.leanVersion,'4.33.1','Supplemental ledger is not pinned to Lean 4.33.1')
 const sourceNames=new Map(),ambiguous=new Set()
 for(const {path,decls} of catalog.files.values())for(const [name,line,kind] of decls)if(kind==='t'){
  if(sourceNames.has(name))ambiguous.add(name)
  sourceNames.set(name,{name,path,line})
 }
 const exact=new Map()
 for(const e of ledger.entries)if(e.sourceKind==='theorem'&&e.paCertificate?.exact_import){
  assert.ok(!exact.has(e.source),'Duplicate supplementary exact source '+e.source)
  exact.set(e.source,e)
 }
 const selected=names.length?names:[...exact.keys()]
 assert.ok(selected.length,'No supplementary exact sources to audit')
 assert.equal(new Set(selected).size,selected.length,'Repeated selected source name')
 const all=new Map()
 for(const name of selected){
  assert.ok(exact.has(name),'Unknown supplementary exact source '+name)
  assert.ok(sourceNames.has(name)&&!ambiguous.has(name),'Unknown or ambiguous Mathlib theorem type '+name)
  all.set(name,sourceNames.get(name))
 }
 return {all,exact}
}
// A single giant Lean expression array eventually hits the compiler's recursion
// limit. Partition the same ordered, deduplicated source inventory; every
// partition is independently audited against the pinned Mathlib environment.
export function sourceTypeBatches(all,limit=600){
 assert.ok(Number.isSafeInteger(limit)&&limit>0,'Invalid source audit batch size')
 assert.ok(all instanceof Map&&all.size>0,'Empty source audit')
 const rows=[...all],batches=[]
 for(let start=0;start<rows.length;start+=limit)batches.push(new Map(rows.slice(start,start+limit)))
 assert.deepEqual(batches.flatMap(batch=>[...batch.keys()]),[...all.keys()])
 return batches
}
function options(args){
 const flags={ledger:'sources/scope-evidence.json',requireExplicit:false,inherit:false,names:[]}
 for(let i=0;i<args.length;i++){
  const arg=args[i]
  if(arg==='--require-explicit')flags.requireExplicit=true
  else if(arg==='--lean-path')flags.inherit=true
  else if(arg==='--check'){} // read-only check is the only supported action
  else if(arg==='--ledger'||arg==='--names-file'){
   const path=args[++i];assert.ok(path&&!path.startsWith('--'),'Missing path after '+arg)
   if(arg==='--ledger')flags.ledger=path
   else{
    const data=JSON.parse(readFileSync(resolve(path),'utf8'))
    const rows=Array.isArray(data)?data:data.entries
    assert.ok(Array.isArray(rows),'Names file must contain an array or entries')
    for(const r of rows){const n=typeof r==='string'?r:r.source;assert.ok(typeof n==='string'&&n.length,'Missing selected source name');flags.names.push(n)}
   }
  }else {assert.ok(!arg.startsWith('-'),'Unknown option '+arg);flags.names.push(arg)}
 }
 return flags
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const {ledger:ledgerPath,requireExplicit,inherit,names}=options(process.argv.slice(2))
 const text=resolve(ledgerPath)===resolve(scopeRoot,scopePath)?readScopeSnapshot(scopeRoot).legacyText:readFileSync(resolve(ledgerPath),'utf8').replaceAll('\r\n','\n'),ledger=JSON.parse(text)
 const {all,exact}=selectedSupplementalTypes(loadCatalog(),ledger,names)
 leanPin()
 const env=environment(checkout(),inherit),batches=sourceTypeBatches(all),
  codes=batches.map(codeForTypes),digest=sha(codes.join('\n-- next independent source type audit --\n'))
 const base='.work/SupplementalTypeDependencies-'+digest.slice(0,16)
 const logs=[],auditBatches=[]
 for(let i=0;i<codes.length;i++){
  const stem=base+(codes.length===1?'':('-batch-'+(i+1))),code=codes[i],part=batches[i]
  save(stem+'.lean',code)
  const log=run('lean',[stem+'.lean'],{env})
  save(stem+'.log',log)
  const chunk=log.trimEnd().split('\n').map(JSON.parse)
  assert.deepEqual(chunk.map(r=>r[0]),[...part.keys()],'Missing or reordered source-type audit batch')
  logs.push(log.trimEnd()+'\n')
  auditBatches.push({sourceSHA256:sha(code),file:stem+'.lean',total:part.size})
 }
 const log=logs.join('')
 save(base+'.log',log)
 const output=log.trimEnd().split('\n').map(JSON.parse),ordered=[...all.keys()]
 assert.equal(output.length,ordered.length,'Missing original type dependency audit')
 const rows=[],failures=[]
 for(let i=0;i<output.length;i++){
  const [name,deps]=output[i]
  assert.equal(name,ordered[i],'Missing or reordered source-type audit')
  const actual=dependencyNames(deps,name+' audited raw type dependencies'),entry=exact.get(name)
  try{checkAuditedSourceType(entry,actual,{requireExplicit})}
  catch(e){failures.push({source:name,actual,reported:entry.mathlibTypeAxioms??null,reportedExact:entry.paCertificate.exact_import.source_type_axioms??null,normalized:entry.normalized??false,error:e.message})}
  rows.push([name,actual])
 }
 const report={mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,ledgerSHA256:sha(text),auditSHA256:digest,auditBatches,
  requireExplicit,total:rows.length,withSourceDependencies:rows.filter(([,deps])=>deps.length).length,records:rows,failures}
 save(base+'.json',pretty(report))
 console.log('Independent source type dependency audit:',rows.length,'supplementary exact sources,',report.withSourceDependencies,'with source-type dependencies,',failures.length,'metadata failures.')
 for(const f of failures)console.log(f.source+': '+f.error)
 console.log('Audit report: '+base+'.json')
 if(failures.length)process.exitCode=1
}
