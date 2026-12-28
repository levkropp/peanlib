// Additive-only storage transaction. No proof credit and no raw removal.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync,existsSync,realpathSync,lstatSync,mkdirSync,rmdirSync,mkdtempSync,renameSync,rmSync,openSync,closeSync,fsyncSync} from 'node:fs'
import {join,dirname,relative,resolve,isAbsolute,sep} from 'node:path'
import {execFileSync} from 'node:child_process'
import {isDeepStrictEqual} from 'node:util'
import {fileURLToPath} from 'node:url'
import {loadStorage,appendManifest,logicalArtifact,storageManifest} from './artifact-storage.mjs'
import {pack,unpack,sha256,readBounded,MAX_RAW,MAX_PACKED,writeExclusiveAtomic} from './compressed-proof-codec.mjs'
import {assertReceiptRevision,reportReplay} from './records.mjs'
const hex=/^[a-f0-9]{64}$/,revision=/^[a-f0-9]{40}$/
const rootDefault=fileURLToPath(new URL('../',import.meta.url))
const read=(root,p,limit=MAX_RAW)=>{
 const absolute=join(root,p),real=realpathSync(absolute),rel=relative(realpathSync(root),real)
 assert.ok(rel&&!isAbsolute(rel)&&rel!=='..'&&!rel.startsWith('..'+sep),'Artifact path escapes root')
 assert.equal(real,absolute,'Symlink artifact or ancestor disallowed')
 return readBounded(real,limit)
}
function paths(p){
 assert.ok(logicalArtifact(p))
 if(p.startsWith('proofs/')){const id=p.slice(7,-5);return {proof:p,task:'tasks/'+id+'.json',replay:'replays/'+id+'.lean',receipt:'evidence/'+id+'.json'}}
 const base=p.slice(0,-'proof.json'.length)
 return {proof:p,task:base+'task.json',replay:base+'Replay.lean',receipt:base+'evidence.json'}
}
function canonical(b){
 assert.ok(Buffer.from(b.toString('utf8').replaceAll('\r\n','\n')).equals(b),'Noncanonical UTF8 or CRLF');return b.toString('utf8')
}
function validateReceipt(root,packet,entry,proofOverride){
 assert.deepEqual(Object.keys(entry).sort(),['path','rawArchiveRevision','sha256'].sort())
 assert.ok(entry.rawArchiveRevision===null||typeof entry.rawArchiveRevision==='string'&&revision.test(entry.rawArchiveRevision),'Explicit immutable archive revision or null required')
 const ps=paths(entry.path),bytes={}
 assert.deepEqual(Object.keys(entry.sha256).sort(),Object.keys(ps).sort())
 for(const [k,p] of Object.entries(ps)){
  assert.match(entry.sha256[k],hex)
  const b=k==='proof'&&proofOverride!==undefined?proofOverride:read(root,p);assert.equal(sha256(b),entry.sha256[k],'Original SHA mismatch '+p)
  assert.ok(b.equals(read(packet,p)),'Independent packet byte mismatch '+p)
  canonical(b);bytes[k]=b
 }
 const receipt=JSON.parse(canonical(bytes.receipt)),task=canonical(bytes.task),proof=canonical(bytes.proof),src=canonical(bytes.replay)
 assertReceiptRevision(receipt,'Append receipt')
 assert.equal(receipt.theory,'pa')
 const t=JSON.parse(task),pr=JSON.parse(proof);assert.deepEqual(t,['pa',pr[1],'?']);assert.equal(pr.length,3);assert.equal(pr[0],'pa')
 assert.deepEqual([receipt.sha256.task,receipt.sha256.proof,receipt.sha256.replay],[entry.sha256.task,entry.sha256.proof,entry.sha256.replay])
 const end='\nend Replay\n',pos=src.indexOf(end);assert.ok(pos>0)
 const raw=receipt.receiptSchema?src:src.slice(0,pos+end.length)
 assert.ok(isDeepStrictEqual(reportReplay(receipt.id,task,proof,raw,src,receipt.verification,receipt.standalone),receipt),'Receipt reconstruction differs')
 return bytes
}
// This check uses a fresh anonymous public remote ref, never local current branch
// or a mutable user-provided URL. Commit must already be accessible locally.
export function createPublicRawVerifier(root){
 const git=(args)=>execFileSync('git',['--no-replace-objects','-c','credential.helper=','-C',root,...args],{timeout:20000,maxBuffer:MAX_RAW+1024*1024,env:{...process.env,GIT_TERMINAL_PROMPT:'0',GIT_NO_LAZY_FETCH:'1'}})
 let main=null
 const acceptedRevisions=new Set()
 // One fresh anonymous remote main snapshot per append/audit transaction.
 // Every distinct archive revision must be an ancestor of this exact snapshot;
 // every file must still match its exact local immutable Git blob byte-for-byte.
 return (p,rev,raw)=>{
  assert.ok(logicalArtifact(p));assert.match(rev,revision);
  if(main===null){main=git(['ls-remote','--exit-code','https://github.com/levkropp/peanlib.git','refs/heads/main']).toString().trim().split(/\s+/)[0];assert.match(main,revision)}
  if(!acceptedRevisions.has(rev)){git(['merge-base','--is-ancestor',rev,main]);acceptedRevisions.add(rev)}
  assert.ok(git(['show',rev+':'+p]).equals(raw),'Public archive bytes/path mismatch')
 }
}
export function checkPublicRaw(root,p,rev,raw){return createPublicRawVerifier(root)(p,rev,raw)}
export function stageAdditive(root,planBytes,planSHA,beforeSHA){
 root=realpathSync(root);assert.match(planSHA,hex);assert.equal(sha256(planBytes),planSHA);assert.match(beforeSHA,hex)
 const plan=JSON.parse(canonical(planBytes));assert.deepEqual(Object.keys(plan).sort(),['entries','independentPacketRoot'].sort())
 const packet=realpathSync(plan.independentPacketRoot),verifyArchive=createPublicRawVerifier(root)
 assert.notEqual(packet,root,'Independent read-back packet must be distinct')
 assert.ok(Array.isArray(plan.entries)&&plan.entries.length>0)
 const mf=join(root,storageManifest),lock=mf+'.append.lock'
 mkdirSync(lock)
 let tmpDir
 try{
  const before=read(root,storageManifest);assert.equal(sha256(before),beforeSHA,'Manifest CAS mismatch')
  const prior=loadStorage(root).manifest,added={},rows=[],seen=new Set()
  for(const e of plan.entries){
   assert.ok(logicalArtifact(e.path)&&!seen.has(e.path)&&!Object.hasOwn(prior.entries,e.path),'Duplicate or immutable registered proof')
   seen.add(e.path)
   const b=validateReceipt(root,packet,e),raw=b.proof
   if(e.rawArchiveRevision!==null)verifyArchive(e.path,e.rawArchiveRevision,raw)
   const wire=pack(raw,'auto')
   assert.ok(unpack(wire,e.sha256.proof).equals(raw),'Raw proof differs after codec roundtrip')
   if(wire.length>=raw.length){rows.push({path:e.path,skipped:'not smaller',sha256:e.sha256});continue}
   const dst=join(root,e.path+'.pnc')
   if(!existsSync(dst))writeExclusiveAtomic(dst,wire)
   const actual=read(root,e.path+'.pnc',MAX_PACKED)
   assert.ok(actual.equals(wire),'Different existing orphan packed artifact')
   assert.ok(unpack(actual,e.sha256.proof).equals(raw),'Actual packed roundtrip differs')
   const row={rawBytes:raw.length,rawSHA256:e.sha256.proof,packedBytes:actual.length,packedSHA256:sha256(actual),rawArchiveRevision:e.rawArchiveRevision}
   added[e.path]=row;rows.push({path:e.path,sha256:e.sha256,...row})
  }
  if(!Object.keys(added).length)return {transportOnly:true,beforeSHA,afterSHA:beforeSHA,rows}
  const next=appendManifest(prior,added),after=Buffer.from(JSON.stringify(next)+'\n')
  // Revalidate all new physical data just before replacing the manifest.
  for(const e of plan.entries)if(added[e.path]){
   const b=validateReceipt(root,packet,e)
   const actual=read(root,e.path+'.pnc',MAX_PACKED);assert.equal(sha256(actual),added[e.path].packedSHA256);assert.ok(unpack(actual,e.sha256.proof).equals(b.proof),'Final actual packed roundtrip differs')
  }
  assert.ok(read(root,storageManifest).equals(before),'Manifest changed while lock held')
  tmpDir=mkdtempSync(join(dirname(mf),'.append-'));const dest=join(tmpDir,'manifest')
  const fd=openSync(dest,'wx');try{writeFileSync(fd,after);fsyncSync(fd)}finally{closeSync(fd)}
  renameSync(dest,mf)
  const saved=loadStorage(root)
  assert.deepEqual(saved.manifest,next)
  for(const [p,e] of Object.entries(added))assert.equal(sha256(saved.bytes(p,e.rawSHA256)),e.rawSHA256)
  return {transportOnly:true,beforeSHA,afterSHA:sha256(after),rows}
 }finally{if(tmpDir)rmSync(tmpDir,{recursive:true,force:true});rmdirSync(lock)}
}
export function auditAppend(root,planBytes,planSHA,previousBytes,previousSHA,report){
 root=realpathSync(root);assert.equal(sha256(planBytes),planSHA);assert.equal(sha256(previousBytes),previousSHA)
 const plan=JSON.parse(canonical(planBytes)),packet=realpathSync(plan.independentPacketRoot),prior=JSON.parse(canonical(previousBytes)),stored=loadStorage(root),verifyArchive=createPublicRawVerifier(root)
 assert.notEqual(packet,root)
 assert.equal(report.beforeSHA,previousSHA);assert.equal(report.afterSHA,sha256(read(root,storageManifest)))
 for(const [p,e] of Object.entries(prior.entries))assert.deepEqual(stored.entry(p),e,'Prior row altered')
 const byPath=new Map(plan.entries.map(e=>[e.path,e]));assert.equal(byPath.size,plan.entries.length)
 assert.equal(report.rows.length,byPath.size)
 const visited=new Set(),added={}
 for(const row of report.rows){
  assert.ok(!visited.has(row.path));visited.add(row.path);const e=byPath.get(row.path);assert.ok(e&&!Object.hasOwn(prior.entries,e.path))
  assert.deepEqual(row.sha256,e.sha256)
  if(row.skipped){assert.equal(row.skipped,'not smaller');assert.equal(stored.entry(e.path),null);validateReceipt(root,packet,e);continue}
  const p=stored.entry(e.path);assert.ok(p);assert.deepEqual(p,{rawBytes:row.rawBytes,rawSHA256:row.rawSHA256,packedBytes:row.packedBytes,packedSHA256:row.packedSHA256,rawArchiveRevision:row.rawArchiveRevision})
  assert.equal(p.rawArchiveRevision,e.rawArchiveRevision)
  const raw=stored.bytes(e.path,e.sha256.proof);validateReceipt(root,packet,e,raw)
  if(e.rawArchiveRevision!==null)verifyArchive(e.path,e.rawArchiveRevision,raw)
  added[e.path]=p
 }
 if(Object.keys(added).length)assert.deepEqual(stored.manifest,appendManifest(prior,added));else assert.deepEqual(stored.manifest,prior)
 return {transportOnly:true,checked:visited.size,added:Object.keys(added).length,afterSHA:report.afterSHA}
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 assert.equal(process.argv.length,6,'usage: node tools/stage-new-artifact-storage.mjs --apply-additive PLAN PLAN_SHA256 BEFORE_MANIFEST_SHA256')
 assert.equal(process.argv[2],'--apply-additive')
 console.log(JSON.stringify(stageAdditive(rootDefault,readBounded(process.argv[3],MAX_RAW),process.argv[4],process.argv[5]),null,2))
}
