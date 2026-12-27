// Lossless storage for the existing scope-evidence-v1 logical ledger.
// Independent of environment.mjs (which uses this module for compatibility).
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readFileSync,writeFileSync,mkdirSync,rmdirSync,renameSync,existsSync,lstatSync,unlinkSync} from 'node:fs'
import {join,dirname,resolve} from 'node:path'
import {execFileSync} from 'node:child_process'

export const scopePath='sources/scope-evidence.json'
export const scopeStorageFormat='peanlib-scope-ledger-sharded-v1'
export const maxShardBytes=8*1024*1024
const hex=/^[0-9a-f]{64}$/
const hash=b=>createHash('sha256').update(b).digest('hex')
const bytes=s=>Buffer.byteLength(s)
const pinned='0df444a360eaa60ab8c11dca51a86af692955474'
const logicalKeys=['schemaVersion','mathlibRevision','leanVersion','entries']
const manifestKeys=['storageFormat','schemaVersion','mathlibRevision','leanVersion','logicalSHA256','logicalBytes','entryCount','shards']
const shardKeys=['path','sha256','bytes','rows']
const keyset=(a,b)=>assert.deepEqual(Object.keys(a).sort(),[...b].sort())
function header(o){
 assert.equal(o.schemaVersion,1,'Unsupported scope evidence schema')
 assert.equal(o.mathlibRevision,pinned,'Scope Mathlib pin mismatch')
 assert.equal(o.leanVersion,'4.33.1','Scope Lean pin mismatch')
 return {schemaVersion:o.schemaVersion,mathlibRevision:o.mathlibRevision,leanVersion:o.leanVersion}
}
function count(n,msg){assert.ok(Number.isSafeInteger(n)&&n>=0,msg)}
function unique(entries){
 assert.ok(Array.isArray(entries),'Scope ledger entries must be an array')
 const seen=new Set()
 for(const e of entries){assert.ok(e&&typeof e==='object'&&!Array.isArray(e)&&typeof e.source==='string'&&e.source.length>0,'Invalid scope source row');assert.ok(!seen.has(e.source),'Duplicate scope source '+e.source);seen.add(e.source)}
}
export function serializeScopeLedger(ledger){
 assert.ok(Array.isArray(ledger.entries),'Scope ledger entries must be an array')
 const fields=Object.entries(ledger).map(([key,value])=>key==='entries'?
  '  "entries": [\n'+value.map(e=>'    '+JSON.stringify(e)).join(',\n')+'\n  ]':
  '  '+JSON.stringify(key)+': '+JSON.stringify(value))
 return '{\n'+fields.join(',\n')+'\n}\n'
}
const shardText=rows=>'[\n'+rows.map(e=>JSON.stringify(e)).join(',\n')+'\n]\n'
const shardPath=d=>'sources/scope-ledger/'+d+'.json'
function parts(entries){
 const shards=[];let rows=[],size=4
 function finish(){
  if(!rows.length)return
  const text=shardText(rows),sha256=hash(text),n=bytes(text)
  assert.ok(n<=maxShardBytes,'Scope shard exceeds size bound')
  shards.push({record:{path:shardPath(sha256),sha256,bytes:n,rows:rows.length},text});rows=[];size=4
 }
 for(const e of entries){
  const n=bytes(JSON.stringify(e))+2
  assert.ok(n+4<=maxShardBytes,'Single scope row exceeds shard bound')
  if(rows.length&&size+n>maxShardBytes)finish()
  rows.push(e);size+=n
 }
 finish();return shards
}
function manifestFor(ledger,shards){
 const text=serializeScopeLedger(ledger)
 return {storageFormat:scopeStorageFormat,...header(ledger),logicalSHA256:hash(text),logicalBytes:bytes(text),entryCount:ledger.entries.length,shards}
}
function fileBytes(path){const st=lstatSync(path);assert.ok(st.isFile()&&!st.isSymbolicLink(),'Scope ledger artifact not regular file '+path);return readFileSync(path)}
export function readScopeSnapshot(root){
 const sources=lstatSync(join(root,'sources'));assert.ok(sources.isDirectory()&&!sources.isSymbolicLink(),'Invalid scope sources directory')
 return readScopeFromArtifacts(path=>{
  if(path!==scopePath){const dir=lstatSync(join(root,'sources','scope-ledger'));assert.ok(dir.isDirectory()&&!dir.isSymbolicLink(),'Invalid scope shard directory')}
  return fileBytes(join(root,path))
 })
}
function readScopeFromArtifacts(readArtifact){
 const physical=readArtifact(scopePath),obj=JSON.parse(physical.toString('utf8'))
 const physicalSHA256=hash(physical)
 if(!Object.hasOwn(obj,'storageFormat')){
  keyset(obj,logicalKeys);header(obj);unique(obj.entries)
  const text=physical.toString('utf8').replaceAll('\r\n','\n')
  return {ledger:obj,legacyText:text,logicalSHA256:hash(text),physicalSHA256,manifest:null,files:{[scopePath]:physicalSHA256}}
 }
 keyset(obj,manifestKeys);assert.equal(obj.storageFormat,scopeStorageFormat)
 assert.equal(JSON.stringify(obj,null,2)+'\n',physical.toString('utf8'),'Noncanonical scope manifest bytes')
 header(obj);assert.match(obj.logicalSHA256,hex);count(obj.logicalBytes,'Invalid logical bytes');count(obj.entryCount,'Invalid row count')
 assert.ok(Array.isArray(obj.shards),'Invalid shard inventory')
 const entries=[],seenPaths=new Set(),files={[scopePath]:physicalSHA256}
 for(const s of obj.shards){
  keyset(s,shardKeys);assert.match(s.sha256,hex)
  assert.equal(s.path,shardPath(s.sha256),'Unsafe or mismatched scope shard path')
  assert.ok(!seenPaths.has(s.path),'Duplicate scope shard path');seenPaths.add(s.path)
  count(s.bytes,'Invalid shard size');count(s.rows,'Invalid shard rows')
  assert.ok(s.bytes<=maxShardBytes&&s.rows>0,'Empty or oversized scope shard')
  const b=readArtifact(s.path)
  assert.equal(b.length,s.bytes,'Scope shard size mismatch '+s.path)
  assert.equal(hash(b),s.sha256,'Scope shard SHA mismatch '+s.path)
  const rows=JSON.parse(b.toString('utf8'))
  assert.ok(Array.isArray(rows));assert.equal(rows.length,s.rows,'Scope shard row count mismatch '+s.path)
  assert.equal(shardText(rows),b.toString('utf8'),'Noncanonical scope shard bytes '+s.path)
  for(const e of rows)entries.push(e)
  files[s.path]=s.sha256
 }
 unique(entries);assert.equal(entries.length,obj.entryCount,'Scope ledger total count mismatch')
 const ledger={...header(obj),entries},legacyText=serializeScopeLedger(ledger)
 assert.equal(bytes(legacyText),obj.logicalBytes,'Logical scope ledger byte count mismatch')
 assert.equal(hash(legacyText),obj.logicalSHA256,'Logical scope ledger SHA mismatch')
 return {ledger,legacyText,logicalSHA256:obj.logicalSHA256,physicalSHA256,manifest:obj,files}
}
function writeImmutable(root,shard){
 const path=join(root,shard.record.path)
 mkdirSync(dirname(path),{recursive:true})
 const dir=lstatSync(dirname(path));assert.ok(dir.isDirectory()&&!dir.isSymbolicLink(),'Invalid scope shard write directory')
 if(existsSync(path)){assert.deepEqual(fileBytes(path),Buffer.from(shard.text),'Conflicting immutable shard');return}
 writeFileSync(path,shard.text,{flag:'wx'})
 assert.equal(hash(fileBytes(path)),shard.record.sha256)
}
function locked(root,work){
 const lock=join(root,'.work','scope-ledger-write.lock')
 mkdirSync(dirname(lock),{recursive:true});mkdirSync(lock) // no stale concurrent writer
 try{return work()}finally{rmdirSync(lock)}
}
function replaceManifest(root,prior,manifest){
 const path=join(root,scopePath)
 assert.equal(hash(fileBytes(path)),prior,'Scope ledger changed before manifest append')
 const tmp=join(dirname(path),'.scope-ledger-'+process.pid+'.tmp')
 let made=false
 try{
  writeFileSync(tmp,JSON.stringify(manifest,null,2)+'\n',{flag:'wx'});made=true
  assert.equal(hash(fileBytes(path)),prior,'Scope ledger changed during manifest append')
  renameSync(tmp,path);made=false
 }finally{if(made)unlinkSync(tmp)}
}
export function migrateScopeLedger(root,expectedPhysicalSHA256){
 return locked(root,()=>{
  const prior=readScopeSnapshot(root)
  if(expectedPhysicalSHA256!==undefined)assert.equal(prior.physicalSHA256,expectedPhysicalSHA256,'Scope migration snapshot changed')
  assert.equal(prior.manifest,null,'Scope ledger already sharded')
  const ledger=prior.ledger
  assert.equal(serializeScopeLedger(ledger),prior.legacyText,'Migration must reproduce original ledger bytes exactly')
  const shards=parts(ledger.entries)
  const manifest=manifestFor(ledger,shards.map(x=>x.record))
  assert.equal(manifest.logicalSHA256,prior.logicalSHA256)
  for(const s of shards)writeImmutable(root,s)
  replaceManifest(root,prior.physicalSHA256,manifest)
  const out=readScopeSnapshot(root);assert.equal(out.logicalSHA256,prior.logicalSHA256)
  return out
 })
}
// Caller must first run the ordinary strict exact-proof append audit; the
// storage layer never confers theorem credit or does a proof comparison.
export function appendScopeStorage(root,prior,merged){
 return locked(root,()=>{
  const current=readScopeSnapshot(root)
  assert.equal(current.physicalSHA256,prior.physicalSHA256,'Scope ledger changed since candidate audit')
  assert.equal(current.logicalSHA256,prior.logicalSHA256,'Scope logical ledger changed since candidate audit')
  keyset(merged,logicalKeys);header(merged);unique(merged.entries)
  const old=current.ledger.entries
  assert.ok(merged.entries.length>old.length,'No scope entries added')
  assert.deepEqual(merged.entries.slice(0,old.length),old,'Scope storage append changed existing rows')
  assert.ok(current.manifest,'Migrate scope ledger before sharded append')
  const shards=parts(merged.entries.slice(old.length))
  for(const s of shards)writeImmutable(root,s)
  const manifest=manifestFor(merged,[...current.manifest.shards,...shards.map(x=>x.record)])
  replaceManifest(root,current.physicalSHA256,manifest)
  const out=readScopeSnapshot(root);assert.equal(out.logicalSHA256,manifest.logicalSHA256)
  return out
 })
}
// Narrow metadata maintenance operation: rename one exact original fresh
// report path only after both physical byte-identical copies are present.
// All theorem/proof/receipt data and every other row remain unchanged.
export function renameScopeFreshReportPath(root,prior,source,oldPath,newPath,expectedSHA256){
 return locked(root,()=>{
  const current=readScopeSnapshot(root)
  assert.equal(current.physicalSHA256,prior.physicalSHA256,'Scope ledger changed since candidate audit')
  assert.equal(current.logicalSHA256,prior.logicalSHA256,'Scope logical ledger changed since candidate audit')
  assert.ok(current.manifest,'Require sharded scope ledger')
  const safe=p=>typeof p==='string'&&/^survey\/[A-Za-z0-9_./-]+\.log$/.test(p)&&p.split('/').every(x=>x&&x!=='.'&&x!=='..')
  assert.ok(safe(oldPath)&&safe(newPath)&&dirname(oldPath)===dirname(newPath)&&oldPath.toLowerCase()!==newPath.toLowerCase(),'Require distinct safe report paths in same directory')
  assert.match(expectedSHA256,hex)
  const oldBytes=fileBytes(join(root,oldPath)),newBytes=fileBytes(join(root,newPath))
  assert.equal(hash(oldBytes),expectedSHA256,'Original report digest mismatch')
  assert.equal(hash(newBytes),expectedSHA256,'Renamed report digest mismatch')
  assert.deepEqual(newBytes,oldBytes,'Renamed report bytes differ')
  const rows=current.ledger.entries,offset=rows.findIndex(e=>e.source===source)
  assert.ok(offset>=0,'Unknown exact source')
  const row=rows[offset],e=row.paCertificate?.exact_import
  assert.ok(row.sourceKind==='theorem'&&e?.kernel===true&&e?.fresh_import===true&&e.normalized===true,'Require exact normalized report source')
  assert.equal(e.fresh_import_report_path,oldPath,'Original report path mismatch')
  assert.equal(e.fresh_import_report_sha256,expectedSHA256,'Original receipt report SHA mismatch')
  assert.equal(rows.filter(r=>r.paCertificate?.exact_import?.fresh_import_report_path===oldPath).length,1,'Original report path is shared')
  assert.ok(!rows.some(r=>r.paCertificate?.exact_import?.fresh_import_report_path===newPath),'New report path already referenced')
  const repaired=structuredClone(row);repaired.paCertificate.exact_import.fresh_import_report_path=newPath
  const entries=rows.slice();entries[offset]=repaired
  let start=0,chosen=-1
  for(const [i,s] of current.manifest.shards.entries()){if(offset>=start&&offset<start+s.rows){chosen=i;break}start+=s.rows}
  assert.ok(chosen>=0)
  const retired=current.manifest.shards[chosen], shardRows=entries.slice(start,start+retired.rows)
  const text=shardText(shardRows),sha256=hash(text),n=bytes(text)
  assert.ok(n<=maxShardBytes,'Replacement shard exceeds size bound')
  const replacement={record:{path:shardPath(sha256),sha256,bytes:n,rows:retired.rows},text}
  const shards=current.manifest.shards.slice();shards[chosen]=replacement.record
  const ledger={...current.ledger,entries},manifest=manifestFor(ledger,shards)
  const oldQuoted=JSON.stringify(oldPath),newQuoted=JSON.stringify(newPath)
  assert.equal(current.legacyText.split(oldQuoted).length,2,'Original path is not unique in ledger bytes')
  assert.equal(serializeScopeLedger(ledger),current.legacyText.replace(oldQuoted,newQuoted),'Unexpected logical ledger change')
  writeImmutable(root,replacement)
  replaceManifest(root,current.physicalSHA256,manifest)
  const out=readScopeSnapshot(root)
  assert.equal(out.legacyText,current.legacyText.replace(oldQuoted,newQuoted))
  assert.equal(out.manifest.entryCount,current.manifest.entryCount)
  assert.ok(!out.manifest.shards.some(s=>s.path===retired.path),'Retired shard still active')
  return {snapshot:out,retiredShard:retired,replacementShard:replacement.record}
 })
}
// Explicit untracked historical-reader materialization; never overwrite the
// canonical manifest, never rewrite a previously exported file.
export function exportScopeLedger(root,out){return exportScopeSnapshot(readScopeSnapshot(root),root,out)}
export function readGitScopeSnapshot(repo,ref){
 assert.ok(typeof ref==='string'&&ref.length>0&&!ref.startsWith('-'),'Expected a Git commit/reference')
 const run=args=>execFileSync('git',['--no-replace-objects','-C',repo,...args],{maxBuffer:256*1024*1024})
 const commit=run(['rev-parse','--verify','--end-of-options',ref+'^{commit}']).toString('utf8').trim()
 assert.match(commit,/^[0-9a-f]{40,64}$/)
 return {...readScopeFromArtifacts(path=>run(['show',commit+':'+path])),commit}
}
export function exportGitScopeLedger(repo,ref,out){return exportScopeSnapshot(readGitScopeSnapshot(repo,ref),repo,out)}
function exportScopeSnapshot(snapshot,root,out){
 const dest=resolve(out);assert.notEqual(dest,resolve(root,scopePath),'Cannot export over canonical manifest')
 mkdirSync(dirname(dest),{recursive:true});writeFileSync(dest,snapshot.legacyText,{flag:'wx'})
 assert.equal(hash(fileBytes(dest)),snapshot.logicalSHA256)
 return {path:dest,bytes:bytes(snapshot.legacyText),sha256:snapshot.logicalSHA256,entries:snapshot.ledger.entries.length}
}
