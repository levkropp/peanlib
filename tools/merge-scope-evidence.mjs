import assert from 'node:assert/strict'
import {readFileSync,writeFileSync,renameSync,mkdirSync} from 'node:fs'
import {resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {here,json,pretty,sha} from './environment.mjs'
import {supplementalCoverage} from './scope-coverage.mjs'
import {loadCatalog,revision} from '../survey/catalog.mjs'

// Append-only integration of already fresh-verified exact fragments. Only the
// candidate entries need revalidation here; the standard release build and
// full independent source audit MUST still validate the entire merged ledger.
// A later promotion or correction must use its own explicit ledger workflow.
export function prepareSupplementalAppend(catalog,ledger,fragments,canonicalNames=new Set()){
 assert.equal(ledger.mathlibRevision,revision);assert.equal(ledger.leanVersion,'4.33.1')
 assert.ok(Array.isArray(ledger.entries)&&Array.isArray(fragments)&&fragments.length)
 const seen=new Set(ledger.entries.map(r=>r.source))
 assert.equal(seen.size,ledger.entries.length,'Existing scope ledger has duplicate names')
 const fresh=[]
 for(const fragment of fragments){
  const entries=Array.isArray(fragment)?fragment:fragment.entries
  if(!Array.isArray(fragment)){
   assert.equal(fragment.schemaVersion,ledger.schemaVersion,'Fragment schema mismatch')
   assert.equal(fragment.mathlibRevision,ledger.mathlibRevision,'Fragment Mathlib mismatch')
   assert.equal(fragment.leanVersion,ledger.leanVersion,'Fragment Lean mismatch')
  }
  assert.ok(Array.isArray(entries)&&entries.length,'Empty exact proof fragment')
  for(const e of entries){
   assert.ok(e.sourceKind==='theorem'&&e.paCertificate?.exact_import,'Expected already exact theorem '+e.source)
   assert.ok(!seen.has(e.source)&&!canonicalNames.has(e.source),'Duplicate exact source '+e.source)
   assert.ok(Array.isArray(e.mathlibTypeAxioms)&&Array.isArray(e.paCertificate.exact_import.source_type_axioms),'New sources need explicit raw dependencies')
   seen.add(e.source);fresh.push(e)
  }
 }
 const subset={...ledger,entries:fresh}
 const result=supplementalCoverage(catalog,new Map(),new Map(),subset)
 assert.equal(result.exact.length,fresh.length,'Exact new source audit incomplete')
 assert.equal(result.pending.length,0,'An exact append must not include pending comparisons')
 return {merged:{...ledger,entries:[...ledger.entries,...fresh]},added:fresh.map(e=>e.source)}
}

// Keep one theorem entry per line, so large nested arithmetic formulas do
// not incur deep pretty-print indentation. JSON structure and proof bytes
// are unchanged; append-only diffs remain reviewable by source entry.
export function serializeScopeLedger(ledger){
 assert.ok(Array.isArray(ledger.entries),'Scope ledger entries must be an array')
 const fields=Object.entries(ledger).map(([key,value])=>key==='entries'?
  '  "entries": [\n'+value.map(e=>'    '+JSON.stringify(e)).join(',\n')+'\n  ]':
  '  '+JSON.stringify(key)+': '+JSON.stringify(value))
 return '{\n'+fields.join(',\n')+'\n}\n'
}
const fragmentPath=x=>typeof x==='string'&&/^survey\/(?:[A-Za-z0-9_-]+\/)+[A-Za-z0-9_-]+\.json$/.test(x)
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const args=process.argv.slice(2),p=[];let write=false,namesPath=null
 for(let i=0;i<args.length;i++){
  if(args[i]==='--write'){assert.equal(write,false,'Repeated --write');write=true}
  else if(args[i]==='--names'){assert.equal(namesPath,null,'Repeated --names');namesPath=args[++i];assert.ok(/^\.work\/[A-Za-z0-9_-]+\.json$/.test(namesPath),'Names output must be a workspace scratch JSON path')}
  else p.push(args[i])
 }
 assert.ok(p.length&&p.every(fragmentPath),'Usage: node tools/merge-scope-evidence.mjs [--write] [--names .work/new-names.json] survey/cohort/entries.json ...')
 assert.equal(new Set(p).size,p.length,'Repeated fragment path')
 const path='sources/scope-evidence.json',prior=readFileSync(here(path))
 const ledger=JSON.parse(prior.toString('utf8')),canon=new Set(json('sources/comparisons.json').declarations.map(x=>x.name))
 const {merged,added}=prepareSupplementalAppend(loadCatalog(),ledger,p.map(json),canon)
 if(write){
  // Hold no stale snapshot across concurrent ledger writers, and perform
  // the final rename only within the same checked Peanlib workspace.
  assert.equal(sha(readFileSync(here(path))),sha(prior),'Existing ledger changed during candidate check')
  mkdirSync(here('.work'),{recursive:true})
  const temp=here('.work','scope-evidence-append-'+process.pid+'.json')
  writeFileSync(temp,serializeScopeLedger(merged),{flag:'wx'})
  assert.equal(sha(readFileSync(here(path))),sha(prior),'Ledger changed before append')
  renameSync(temp,here(path))
 }
 if(namesPath){mkdirSync(here('.work'),{recursive:true});writeFileSync(here(namesPath),pretty(added))}
 console.log(JSON.stringify({ok:true,write,added:added.length,names:added,requiresFullReleaseAudit:true}))
}
