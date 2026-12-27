// Independent storage-only audit. No theorem or checker provenance is changed.
import assert from 'node:assert/strict'
import {existsSync,readFileSync,realpathSync} from 'node:fs'
import {join,resolve,relative,sep} from 'node:path'
import {spawnSync} from 'node:child_process'
import {loadStorage,storageManifest,logicalArtifact} from './artifact-storage.mjs'
import {unpack,readBounded,MAX_RAW,MAX_PACKED,sha256} from './compressed-proof-codec.mjs'
import {reportReplay,assertReceiptRevision} from './records.mjs'
const [mode,invPath,invSha,...rest]=process.argv.slice(2)
assert.ok(['--staged','--additive','--packed-only'].includes(mode)&&invPath&&/^[a-f0-9]{64}$/.test(invSha)&&!rest.length)
const rawRoot=resolve(process.env.PEANLIB_STORAGE_SOURCE_ROOT??'.'),packedRoot=resolve(process.env.PEANLIB_STORAGE_STAGE_ROOT??rawRoot)
const rawInv=readFileSync(invPath);assert.equal(sha256(rawInv),invSha);const inv=JSON.parse(rawInv);assert.equal(inv.countsTowardCoverage,false)
const storage=loadStorage(packedRoot),m=storage.manifest;assert.equal(m.historicRawRevision,inv.baseRevision)
const eligible=new Map(inv.eligible.map(e=>[e.proofPath,e]));assert.equal(eligible.size,inv.eligible.length)
const keys=Object.keys(m.entries);assert.ok(keys.length>0)
let n=0,rawBytes=0,packedBytes=0
const read=(p,max=MAX_RAW)=>{const path=join(rawRoot,p),rp=relative(realpathSync(rawRoot),realpathSync(path));assert.ok(rp&&!rp.startsWith('..'+sep)&&!rp.startsWith('/'));return readBounded(path,max)}
for(const p of keys){
 const row=eligible.get(p),e=m.entries[p];assert.ok(row&&logicalArtifact(p));assert.equal(row.rawSHA256,e.rawSHA256);assert.equal(row.rawBytes,e.rawBytes)
 const old=spawnSync('git',['--no-replace-objects','-C',rawRoot,'show',inv.baseRevision+':'+p],{encoding:null,maxBuffer:MAX_RAW+1})
 if(old.error)throw old.error;assert.equal(old.status,0);const raw=old.stdout;assert.equal(sha256(raw),row.rawSHA256)
 const packed=readBounded(join(packedRoot,p+'.pnc'),MAX_PACKED);assert.equal(packed.length,e.packedBytes);assert.equal(sha256(packed),e.packedSHA256);assert.deepEqual(unpack(packed,row.rawSHA256),raw);assert.deepEqual(storage.bytes(p,row.rawSHA256),raw)
 if(mode==='--packed-only')assert.ok(!existsSync(join(packedRoot,p)),'physical raw remains '+p)
 else assert.deepEqual(read(p),raw,'physical raw changed '+p)
 const task=read(row.taskPath),replay=read(row.replayPath),receiptRaw=read(row.evidencePath),r=JSON.parse(receiptRaw.toString('utf8'));assert.equal(sha256(receiptRaw),row.evidenceSHA256);assertReceiptRevision(r,p)
 assert.deepEqual([sha256(task),sha256(raw),sha256(replay)],[row.taskSHA256,row.rawSHA256,row.replaySHA256])
 const text=replay.toString('utf8'),suffix='\nend Replay\n',end=text.indexOf(suffix);assert.ok(end>0)
 assert.deepEqual(reportReplay(r.id,task.toString('utf8'),raw.toString('utf8'),r.receiptSchema?text:text.slice(0,end+suffix.length),text,r.verification,r.standalone),r)
 n++;rawBytes+=raw.length;packedBytes+=packed.length
}
for(const x of inv.excluded){assert.ok(!storage.entry(x.proofPath));assert.ok(existsSync(join(rawRoot,x.proofPath)),'Excluded raw is missing '+x.proofPath)}
for(const row of inv.eligible){if(!storage.entry(row.proofPath))assert.ok(existsSync(join(rawRoot,row.proofPath)),'Unmigrated raw is missing '+row.proofPath)}
console.log(JSON.stringify({schema:'peanlib-independent-storage-audit-v1',mode,baseRevision:inv.baseRevision,inventorySHA256:invSha,manifestSHA256:sha256(readFileSync(join(packedRoot,storageManifest))),eligible:eligible.size,checked:n,unmigrated:eligible.size-n,excluded:inv.excluded.length,rawBytes,packedBytes,byteSaving:rawBytes-packedBytes,allHistoricalProofBytesEqual:true,allReceiptIdentitiesReconstructed:true,countsTowardCoverage:false,newKernelCheck:false}))
