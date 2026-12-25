import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {prover,saveResult} from '../tools/prover.mjs'
import {json,read,sha,checkedPin,pin,pretty,save} from '../tools/environment.mjs'
import {reportReplay,assertReceiptRevision} from '../tools/records.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import {createReceiptIndex} from '../tools/receipt-index.mjs'
const original='survey/nat-rootlane-bits/evidence/struct_ea79627a2fa88d0f'
const task=json(original+'/task.json'),draft=json(original+'/proof.json'),historical=json(original+'/evidence.json')
const names=['Nat.bit_mod_two','Nat.bodd_bit']
const oldHashes=Object.fromEntries(['task.json','proof.json','evidence.json','Replay.lean'].map(f=>[f,sha(read(original+'/'+f))]))
const worker=prover([])
let result
try{result=await worker.verify(task,draft)}finally{await worker.close()}
assert.ok(result.ok&&result.kernel&&result.summary.standalone)
assert.equal(result.evidence.peanis,checkedPin)
assert.equal(result.evidence.receiptSchema,'peanis/checked-pa/v1')
assert.equal(result.evidence.verification.verificationSource,'linked-stock-v1')
assert.equal(result.evidence.sha256.task,historical.sha256.task)
assert.equal(result.evidence.sha256.proof,historical.sha256.proof)
assert.deepEqual(result.evidence.zeroAxiomDeclarations,historical.zeroAxiomDeclarations)
assert.equal(result.evidence.ordinaryExportPremise,historical.ordinaryExportPremise)
const out='.work/dual-provenance-live'
saveResult(result,out)
const e=json(out+'/evidence.json');const src=read(out+'/Replay.lean')
assert.deepEqual(reportReplay(e.id,read(out+'/task.json'),read(out+'/proof.json'),src,src,e.verification,e.standalone),e)
assertReceiptRevision(e)
const ledger=json('sources/scope-evidence.json'),old=ledger.entries.filter(r=>names.includes(r.source))
assert.equal(old.length,2)
const newRows=structuredClone(old)
for(const r of newRows){const c=r.paCertificate;Object.assign(c,{task_path:out+'/task.json',proof_path:out+'/proof.json',replay_path:out+'/Replay.lean',evidence_path:out+'/evidence.json',task_sha256:e.sha256.task,proof_sha256:e.sha256.proof,replay_sha256:e.sha256.replay})}
const selection={...ledger,entries:newRows}
assert.equal(supplementalCoverage(loadCatalog(),new Map(),new Map(),selection).exact.length,2)
const both=createReceiptIndex({canonicalIds:[],ledger:{...ledger,entries:[old[0],newRows[1]]}}).lookup(read(out+'/task.json'),{artifacts:true})
assert.equal(both.receipts.length,2)
assert.deepEqual(new Set(both.receipts.map(r=>r.peanis)),new Set([pin,checkedPin]))
for(const f of Object.keys(oldHashes))assert.equal(sha(read(original+'/'+f)),oldHashes[f])
for(const mutate of [r=>r.receiptSchema='unknown',r=>r.peanis=pin]){
 const z=structuredClone(e);mutate(z);assert.throws(()=>assertReceiptRevision(z))
}
for(const mutate of [v=>v.checkerRevision=pin,v=>v.verifiedBool=false,v=>v.verificationSource='other',v=>v.taskPinned=false,v=>v.preflight.issues=['changed'],v=>v.normalizedGoal=['bot'],v=>v.stdout+='extra']){
 const v=structuredClone(e.verification);mutate(v);assert.throws(()=>reportReplay(e.id,read(out+'/task.json'),read(out+'/proof.json'),src,src,v,e.standalone))
}
console.log('Actual opt-in producer: new schema and dual receipt index pass; existing historical evidence unchanged; no coverage added')

