// Additive only; never removes or rewrites a raw proof, receipt or Replay.
import assert from 'node:assert/strict'
import {existsSync,readFileSync,writeFileSync,mkdtempSync,renameSync,rmSync,realpathSync,mkdirSync} from 'node:fs'
import {join,dirname,resolve} from 'node:path'
import {spawnSync} from 'node:child_process'
import {root as toolRoot} from './environment.mjs'
import {logicalArtifact,storageManifest,loadStorage} from './artifact-storage.mjs'
import {pack,unpack,sha256,readBounded,writeExclusiveAtomic,MAX_RAW,MAX_PACKED} from './compressed-proof-codec.mjs'
import {reportReplay,assertReceiptRevision} from './records.mjs'
const args=process.argv.slice(2);assert.equal(args.shift(),'--apply-additive','Explicit additive flag required')
const root=resolve(process.env.PEANLIB_STORAGE_SOURCE_ROOT??toolRoot),stageRoot=resolve(process.env.PEANLIB_STORAGE_STAGE_ROOT??toolRoot);
const read=p=>readBounded(join(root,p),MAX_RAW).toString('utf8').replaceAll('\r\n','\n');
mkdirSync(join(stageRoot,'sources'),{recursive:true});
const artifactStorage=loadStorage(stageRoot);
const mode=process.env.PEANLIB_STORAGE_CODEC??'raw';assert.ok(['raw','auto'].includes(mode));
const invFile=args.shift(),expectedInv=args.shift(),start=Number(args.shift()),limit=Number(args.shift())
assert.ok(invFile&&/^[0-9a-f]{64}$/.test(expectedInv)&&Number.isSafeInteger(start)&&start>=0&&Number.isSafeInteger(limit)&&limit>0&&args.length===0,'Usage --apply-additive INVENTORY INVENTORY_SHA256 START LIMIT')
const invBytes=readFileSync(invFile);assert.equal(sha256(invBytes),expectedInv,'inventory changed');const inv=JSON.parse(invBytes)
assert.equal(inv.kind,'peanlib-proof-storage-inventory-v1');assert.equal(inv.countsTowardCoverage,false)
const base=inv.baseRevision;assert.match(base,/^[0-9a-f]{40}$/)
const git=(args)=>{const p=spawnSync('git',['--no-replace-objects','-C',root,...args],{encoding:'utf8',maxBuffer:64<<20});if(p.error)throw p.error;assert.equal(p.status,0,p.stderr);return p.stdout}
git(['merge-base','--is-ancestor',base,'HEAD'])
const historic=new Set(git(['ls-tree','-r','--name-only','-z',base]).trimEnd().split('\0'))
const manifest=structuredClone(artifactStorage.manifest)
if(manifest.historicRawRevision!==undefined)assert.equal(manifest.historicRawRevision,base)
else manifest.historicRawRevision=base
const rows=inv.eligible.slice(start,start+limit)
assert.ok(rows.length>0&&new Set(rows.map(x=>x.proofPath)).size===rows.length)
const staged=[],skipped=[]
for(const x of rows){
 const p=x.proofPath;try{assert.ok(logicalArtifact(p)&&historic.has(p),'Logical original not tracked at historic raw revision '+p)
 const task=read(x.taskPath),proof=read(p),replay=read(x.replayPath),receiptRaw=readBounded(join(root,x.evidencePath),MAX_RAW),receipt=JSON.parse(receiptRaw.toString('utf8'))
 assert.equal(sha256(receiptRaw),x.evidenceSHA256,'receipt bytes changed '+p)
 assertReceiptRevision(receipt,p)
 assert.deepEqual([receipt.sha256.task,receipt.sha256.proof,receipt.sha256.replay],[x.taskSHA256,x.rawSHA256,x.replaySHA256])
 assert.equal(receipt.peanis,x.checkerRevision)
 assert.equal(receipt.receiptSchema??null,x.receiptSchema)
 assert.equal(receipt.verification.producerCommand??null,x.producerCommand)
 const suffix='\nend Replay\n',end=replay.indexOf(suffix)
 assert.ok(end>0)
 assert.deepEqual(reportReplay(receipt.id,task,proof,receipt.receiptSchema?replay:replay.slice(0,end+suffix.length),replay,receipt.verification,receipt.standalone),receipt,'Recorded receipt reconstruction failed '+p)
 const physical=join(root,p),raw=readBounded(physical,MAX_RAW)
 assert.equal(sha256(raw),x.rawSHA256,'physical original changed '+p);assert.equal(raw.length,x.rawBytes);assert.deepEqual(Buffer.from(proof),raw)
 // Require Git historical raw blob content identity, not merely pathname ancestry.
 const old=spawnSync('git',['--no-replace-objects','-C',root,'show',base+':'+p],{encoding:null,maxBuffer:MAX_RAW+1})
 if(old.error)throw old.error;assert.equal(old.status,0);assert.deepEqual(old.stdout,raw,'historic committed raw varies '+p)
 const packedPath=join(stageRoot,p+'.pnc');mkdirSync(dirname(packedPath),{recursive:true})
 let packed
 if(existsSync(packedPath)){
   packed=readBounded(packedPath,MAX_PACKED);assert.deepEqual(unpack(packed,x.rawSHA256),raw,'Existing packed bytes differ; no overwrite '+p)
 }else {
   packed=pack(raw,mode)
   if(packed.length>=raw.length){skipped.push({proofPath:p,reason:'no net compressed byte saving'});continue}
   writeExclusiveAtomic(packedPath,packed)
 }
 assert.deepEqual(unpack(packed,x.rawSHA256),raw)
 assert.ok(packed.length<raw.length,'Existing packed representation has no size benefit '+p)
 assert.deepEqual(readBounded(packedPath,MAX_PACKED),packed)
 const e={rawBytes:raw.length,rawSHA256:x.rawSHA256,packedBytes:packed.length,packedSHA256:sha256(packed)}
 if(Object.hasOwn(manifest.entries,p))assert.deepEqual(manifest.entries[p],e)
 else manifest.entries[p]=e
 staged.push({proofPath:p,...e,codec:packed[9]===0?'deflate':'brotli',taskSHA256:x.taskSHA256,replaySHA256:x.replaySHA256,evidenceSHA256:x.evidenceSHA256,checkerRevision:x.checkerRevision,recordedReceiptAudited:true,exactByteRoundtrip:true,newKernelCheck:false})
}catch(error){skipped.push({proofPath:p,reason:String(error?.message??error).slice(0,2000)})}
}
// Atomic same-filesystem metadata replacement after every completed batch, raw remains intact on interrupted staging.
// Existing orphan packed file is accepted on retry only via same historical receipt and exact byte roundtrip.
manifest.entries=Object.fromEntries(Object.entries(manifest.entries).sort(([a],[b])=>a<b?-1:a>b?1:0))
const dst=join(stageRoot,storageManifest),tmp=mkdtempSync(join(dirname(dst),'.storage-stage-'))
try{const f=join(tmp,'manifest.json');writeFileSync(f,JSON.stringify(manifest)+'\n',{flag:'wx'});renameSync(f,dst)}finally{rmSync(tmp,{recursive:true,force:true})}
console.log(JSON.stringify({schema:'peanlib-additive-migration-batch-v1',baseRevision:base,codecMode:mode,inventorySHA256:expectedInv,countsTowardCoverage:false,start,limit,staged,skipped,rawFilesRemoved:0,manifestSHA256:sha256(readFileSync(dst)),rawBytes:staged.reduce((n,x)=>n+x.rawBytes,0),packedBytes:staged.reduce((n,x)=>n+x.packedBytes,0)}))
