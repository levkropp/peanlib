import assert from 'node:assert/strict'
import {read,json,sha} from '../tools/environment.mjs'
import {loadSourceCertificate} from '../tools/source-certificate.mjs'
import {parseOptions,audit,supportingReceipt} from '../tools/audit-source-certificates.mjs'
const mode='source-host-records',s='Dioph.div_dioph',primary='Int.cast_npow',alias='Dioph.diophFn_comp1'
const opts=(...extra)=>parseOptions(['--mode',mode,'--name',s,...extra])
const ledgerHash=sha(read('sources/scope-evidence.json')),ledger=json('sources/scope-evidence.json')
const old=await audit(opts())
assert.ok(old.ok);assert.equal(old.counts.uniquePAProofs,1);assert.equal(old.supportingReceiptsIncluded,undefined)
assert.equal(old.sources[0].supportingReceipts,undefined)
assert.throws(()=>opts('--include-supports','--include-supports'),/Repeated/)
const include=await audit(opts('--include-supports','--name',alias))
assert.ok(include.ok);assert.equal(include.supportingReceiptsIncluded,true)
assert.equal(include.counts.selectedSources,2);assert.equal(include.counts.uniquePAProofs,2)
assert.equal(include.counts.newPassedPAReplays,0)
const row=include.sources.find(q=>q.name===s)
assert.equal(row.supportingReceipts.length,1)
const supportKey=row.supportingReceipts[0].receiptKey
assert.ok(include.receipts.find(q=>q.key===supportKey).supportingSources.includes(s))
assert.deepEqual(include.receipts.find(q=>q.key===supportKey).sources,[])
assert.equal(include.sources.find(q=>q.name===alias).supportingReceipts.length,0)
const overlap=await audit(opts('--include-supports','--name',primary))
assert.ok(overlap.ok);assert.equal(overlap.counts.uniquePAProofs,2)
const shared=overlap.receipts.find(q=>q.key===supportKey)
assert.ok(shared.sources.includes(primary)&&shared.supportingSources.includes(s))
assert.equal(shared.locations.length,1)
const ref=loadSourceCertificate(s).metadata.sourceMatch.supportingPACertificates[0]
const corrupt=structuredClone(ref);corrupt.sha256.proof='0'.repeat(64)
assert.throws(()=>supportingReceipt(new Map(),corrupt,s,ledger,new Map()),/differs from recorded bytes/)
const unsafe=structuredClone(ref);unsafe.task_path='../outside.json'
assert.throws(()=>supportingReceipt(new Map(),unsafe,s,ledger,new Map()),/unsafe supporting receipt path/)
if(process.argv.includes('--replay')){
 const fresh=await audit(parseOptions(['--mode','pa-replay','--include-supports','--name',s,'--name',primary,'--jobs','2']))
 assert.ok(fresh.ok,JSON.stringify(fresh));assert.equal(fresh.counts.uniquePAProofs,2);assert.equal(fresh.counts.newPassedPAReplays,2)
 assert.ok(fresh.receipts.every(q=>q.check.newKernelCheck&&q.check.newStandaloneCheck))
 assert.deepEqual(fresh.receipts.map(q=>q.key).sort(),overlap.receipts.map(q=>q.key).sort())
}
assert.equal(sha(read('sources/scope-evidence.json')),ledgerHash)
console.log('Support-aware supplementary audit: default unchanged, exact support references, no duplicate primary/support replay, invalid path and hash rejected.')
