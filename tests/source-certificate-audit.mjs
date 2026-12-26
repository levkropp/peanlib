import assert from 'node:assert/strict'
import {json,read,sha,run} from '../tools/environment.mjs'
import {parseOptions,audit} from '../tools/audit-source-certificates.mjs'
import {loadSourceCertificate,prepareSourceCertificateBatch} from '../tools/source-certificate.mjs'
const mode='source-host-records',a='Nat.succPNat_inj',b='Nat.succPNat_injective',normalized='PNat.lt_add_left'
const options=parseOptions(['--mode',mode,'--name',a,'--name',b,'--name',normalized,'--jobs','2'])
assert.throws(()=>parseOptions([]),/Explicit audit/)
assert.throws(()=>parseOptions(['--mode','pa-replay','--all']),/explicit --limit/)
assert.throws(()=>parseOptions(['--mode',mode,'--cohort','../scope']),/relative survey/)
assert.throws(()=>parseOptions(['--mode',mode,'--name',a,'--jobs','9']),/Invalid/)
assert.throws(()=>parseOptions(['--mode',mode,'--name',a,'--all','--limit','1']),/exactly one/)
assert.throws(()=>parseOptions(['--mode',mode,'--name',a,'--name',a]),/Repeated selection/)
const ledgerSHA=sha(read('sources/scope-evidence.json')),r=await audit(options)
// Shared preparation must return exactly the individually audited source and
// receipt bytes, including a real normalized and an unconditional composed proof.
const actualBatch=[a,b,normalized,'Nat.Prime.sq_add_sq']
const prepared=prepareSourceCertificateBatch(actualBatch)
assert.equal(prepared.ledgerSHA256,ledgerSHA);assert.ok(Object.isFrozen(prepared))
for(const n of actualBatch)assert.deepEqual(prepared.load(n),loadSourceCertificate(n))
assert.throws(()=>prepared.load('Not.Real'),/not included/)
assert.throws(()=>prepareSourceCertificateBatch([a,a]),/unique/)
assert.throws(()=>prepareSourceCertificateBatch([a,'Not.Real']),/unique exact/)
const leaked=prepared.load(a);leaked.metadata.sourceMatch.evidence.theorem='forged'
assert.deepEqual(prepared.load(a),loadSourceCertificate(a),'Returned metadata must not mutate the private audited batch')
assert.ok(r.ok);assert.equal(r.scopeLedgerSHA256,ledgerSHA);assert.equal(r.newExactSourceChecks,0)
assert.equal(r.counts.recordedSourceAudits,3);assert.equal(r.counts.uniquePAProofs,2)
const aliases=r.receipts.find(q=>q.sources.includes(a))
assert.deepEqual(aliases.sources,[a,b]);assert.equal(aliases.locations.length,1)
assert.equal(aliases.check.newKernelCheck,false);assert.equal(aliases.check.newStandaloneCheck,false)
for(const n of [a,b])assert.equal(r.sources.find(s=>s.name===n).receiptKey,aliases.key)
for(const s of r.sources){assert.equal(s.host.status,'recorded-evidence-audited');assert.equal(s.host.newFreshImportCheck,false);assert.ok(s.host.exactEvidence.comparison_path&&s.host.exactEvidence.fresh_import_path)}
assert.notEqual(r.sources.find(s=>s.name===a).host.theorem,r.sources.find(s=>s.name===b).host.theorem)
const norm=r.sources.find(s=>s.name===normalized)
assert.equal(norm.host.normalized,true);assert.deepEqual(norm.host.sourceTypeAxioms,['propext']);assert.deepEqual(norm.host.savedTheoremAxioms,[])
const page=await audit(parseOptions(['--mode',mode,'--cohort','scope-proofs','--limit','2','--offset','1']))
assert.ok(page.ok);assert.equal(page.counts.selectedSources,2);assert.equal(page.selection.nextOffset,3)
assert.throws(()=>run(process.execPath,['tools/audit-source-certificates.mjs','--mode','pa-replay','--all']),/returned 2/)
const pending=json('sources/scope-evidence.json').entries.find(e=>e.sourceKind==='theorem'&&e.paCertificate&&!e.paCertificate.exact_import)
const bad=JSON.parse(run(process.execPath,['tools/audit-source-certificates.mjs','--mode',mode,'--name',pending?.source??'Not.Real','--name','RiemannHypothesis'],{status:1}))
assert.equal(bad.ok,false);assert.equal(bad.counts.failedSources,2);assert.equal(bad.counts.uniquePAProofs,0)
assert.equal(sha(read('sources/scope-evidence.json')),ledgerSHA)
if(process.argv.includes('--replay')){
 const fresh=await audit(parseOptions(['--mode','pa-replay','--name','Nat.div2_zero','--name','Int.natAbs_surjective','--name',a,'--name',b,'--jobs','2']))
 assert.ok(fresh.ok,JSON.stringify(fresh));assert.equal(fresh.counts.uniquePAProofs,3);assert.equal(fresh.counts.newPassedPAReplays,3)
 assert.equal(fresh.newExactSourceChecks,0);assert.ok(fresh.receipts.every(q=>q.check.newKernelCheck&&q.check.newStandaloneCheck))
 assert.ok(fresh.receipts.some(q=>q.check.arithmeticInterpretation===true));assert.ok(fresh.receipts.some(q=>q.check.arithmeticInterpretation===false))
}
console.log('Supplementary batch audit passed: exact-name/cohort paging, actual shared PA lineage deduplication, separate host provenance, and rejection of pending/unknown sources.')
