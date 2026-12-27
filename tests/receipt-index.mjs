import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync,unlinkSync,rmdirSync} from 'node:fs'
import {join,relative} from 'node:path'
import {here,json,read,line,sha} from '../tools/environment.mjs'
import {createReceiptIndex} from '../tools/receipt-index.mjs'
const ledger=json('sources/scope-evidence.json'),records=ledger.entries.filter(r=>r.sourceKind==='theorem'&&r.paCertificate)
const pending=records.find(r=>!r.paCertificate.exact_import);assert.ok(pending,'Expected a supplementary PA-only receipt fixture')
const subset=entries=>({...ledger,entries})
const canonicalTask=read('tasks/nat_dist_comm.json')
const canonical=createReceiptIndex({canonicalIds:['nat_dist_comm'],ledger:subset([])})
const found=canonical.lookup(JSON.parse(canonicalTask),{expectedSHA256:sha(canonicalTask)})
assert.equal(found.receipts.length,1);assert.equal(found.ambiguousProofLineage,false);assert.equal(found.preferredEvidencePath,found.receipts[0].evidencePath);assert.equal(found.receipts[0].taskPath,'tasks/nat_dist_comm.json')
assert.equal(found.receipts[0].proofPath,'proofs/nat_dist_comm.json')
assert.equal(found.receipts[0].replayPath,'replays/nat_dist_comm.lean')
assert.equal(found.receipts[0].auditedReceipt,true);assert.equal(found.receipts[0].newKernelCheck,false);assert.equal(found.receipts[0].exactSourceCredit,false)
assert.equal(canonical.lookup(JSON.stringify(JSON.parse(canonicalTask),null,2)+'\n'),null,'Equivalent JSON is not the exact task pin')
assert.throws(()=>canonical.lookup(canonicalTask,{expectedSHA256:'0'.repeat(64)}),/exact task bytes/)
function artifactPaths(c){
 const base=c.evidence_path.split('/').slice(0,-1).join('/')
 return {task:c.task_path??base+'/task.json',proof:c.proof_path??base+'/proof.json',replay:c.replay_path??base+'/Replay.lean',evidence:c.evidence_path}
}
const pendingPaths=artifactPaths(pending.paCertificate)
const pendingIndex=createReceiptIndex({canonicalIds:[],ledger:subset([pending])})
const pendingHit=pendingIndex.lookup(read(pendingPaths.task))
assert.equal(pendingHit.receipts.length,1)
assert.deepEqual(pendingHit.receipts[0].sources,[{kind:'supplementary',source:pending.source,exactPreviouslyRecorded:false}])
assert.equal(pendingHit.receipts[0].exactSourceCredit,false)
// Use an actual task with multiple independently checked receipt lineages.
// Pending-source status changes as exact ports land; it is not a requirement
// of this ambiguity test. Distinct certificates are not conflicts.
const variants=[...Map.groupBy(records,r=>r.paCertificate.task_sha256).values()].find(rows=>
 new Set(rows.map(r=>r.paCertificate.evidence_path)).size>1&&
 new Set(rows.map(r=>JSON.stringify([r.paCertificate.proof_sha256,r.paCertificate.replay_sha256]))).size>1)
assert.ok(variants,'Expected an actual task with multiple independently checked receipt lineages')
const variantIndex=createReceiptIndex({canonicalIds:[],ledger:subset(variants)})
const variantHit=variantIndex.lookup(read(artifactPaths(variants[0].paCertificate).task))
assert.ok(variantHit.receipts.length>1);assert.equal(variantHit.ambiguousProofLineage,true);assert.equal(variantHit.preferredEvidencePath,null);assert.ok(variantHit.proofLineageCount>1)
assert.ok(variantHit.receipts.every(r=>r.auditedReceipt&&r.exactSourceCredit===false))

const grouped=Map.groupBy(records,r=>JSON.stringify(artifactPaths(r.paCertificate)))
const pair=[...grouped.values()].find(rows=>rows.length>1)?.slice(0,2)
assert.ok(pair,'Expected actual shared supplementary receipt fixture')
const pairTask=read(artifactPaths(pair[0].paCertificate).task)
const shared=createReceiptIndex({canonicalIds:[],ledger:subset(pair)})
const sharedHit=shared.lookup(pairTask)
assert.equal(sharedHit.receipts.length,1);assert.equal(sharedHit.receipts[0].sources.length,2)
const conflict=structuredClone(pair);conflict[1].paCertificate.proof_sha256='0'.repeat(64)
assert.throws(()=>createReceiptIndex({canonicalIds:[],ledger:subset(conflict)}),/conflicting receipt/)
const alternate=records.find(r=>r.paCertificate.task_sha256!==pair[0].paCertificate.task_sha256)
assert.ok(alternate)
const substituted=structuredClone(pair[0]);substituted.paCertificate.proof_path=artifactPaths(alternate.paCertificate).proof
const badProof=createReceiptIndex({canonicalIds:[],ledger:subset([substituted])})
assert.throws(()=>badProof.lookup(pairTask),/changed the requested goal|receipt mismatch/)
const outside=structuredClone(pending);outside.paCertificate.task_path='../outside.json'
assert.throws(()=>createReceiptIndex({canonicalIds:[],ledger:subset([outside])}),/repository-relative/)
// Use copies of an actual receipt under private .work only. A lookup after
// the original audited evidence or replay bytes have changed must fail.
mkdirSync(here('.work'),{recursive:true})
const tmp=mkdtempSync(here('.work','receipt-index-')),name=p=>relative(here(),p).replaceAll('\\','/')
const copy=structuredClone(pending),c=copy.paCertificate
const copied={}
for(const [kind,path] of Object.entries(pendingPaths)){
 const target=join(tmp,kind);writeFileSync(target,read(path));copied[kind]=target;c[kind+'_path']=name(target)
}
try{
 const live=createReceiptIndex({canonicalIds:[],ledger:subset([copy])}),task=read(c.task_path)
 assert.ok(live.lookup(task)?.receipts[0].auditedReceipt)
 const taskBytes=readFileSync(copied.task);writeFileSync(copied.task,Buffer.concat([taskBytes,Buffer.from('\n')]))
 assert.throws(()=>live.lookup(task),/exact task bytes changed/)
 writeFileSync(copied.task,taskBytes)
 const proofBytes=readFileSync(copied.proof);writeFileSync(copied.proof,Buffer.concat([proofBytes,Buffer.from('\n')]))
 assert.throws(()=>live.lookup(task),/current proof\/replay receipt mismatch/)
 writeFileSync(copied.proof,proofBytes)
 const replay=readFileSync(copied.replay);writeFileSync(copied.replay,Buffer.concat([replay,Buffer.from('\n')]))
 assert.throws(()=>live.lookup(task))
 writeFileSync(copied.replay,replay)
 assert.ok(live.lookup(task)?.receipts[0].auditedReceipt)
 const evidence=readFileSync(copied.evidence);writeFileSync(copied.evidence,Buffer.concat([evidence,Buffer.from('\n')]))
 assert.throws(()=>live.lookup(task),/receipt changed since candidate indexing/)
 writeFileSync(copied.evidence,evidence)
 const badClaim=structuredClone(copy);badClaim.paCertificate.task_sha256='0'.repeat(64)
 assert.throws(()=>createReceiptIndex({canonicalIds:[],ledger:subset([badClaim])}),/conflicting receipt/)
}finally{
 for(const p of Object.values(copied))unlinkSync(p)
 rmdirSync(tmp)
}
console.log('Task-hash receipt index verifies canonical and supplementary pending/shared receipts, exact bytes, per-source conflicts, path substitutions, and changed receipt/replay bytes. No source credit granted.')
