import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,readFileSync,unlinkSync,rmdirSync} from 'node:fs'
import {join} from 'node:path'
import {here,json,read,sha} from '../tools/environment.mjs'
import {sourceCertificate,exportSourceCertificate} from '../tools/source-certificate.mjs'
const name='Nat.div2_val',full=sourceCertificate(name,'full')
assert.equal(full.name,name);assert.equal(full.state,'verified');assert.equal(full.supplemental,true)
assert.equal(full.canonicalLibraryMembership,false);assert.equal(full.canonicalLibraryId,null);assert.equal(full.recordedExactSourceMatch,true)
assert.equal(full.newKernelCheck,false);assert.equal(full.newExactImportCheck,false)
assert.equal(full.sourceMatch.recordedFreshImport,true);assert.deepEqual(full.sourceMatch.savedTheoremAxioms,[]);assert.deepEqual(full.sourceMatch.additionalPremises,[])
const r=full.receipt
assert.equal(full.artifactText.task,read(r.taskPath));assert.equal(full.artifactText.proof,read(r.proofPath))
assert.equal(full.artifactText.replay,read(r.replayPath));assert.equal(full.artifactText.evidence,read(r.evidencePath))
for(const k of ['task','proof','replay'])assert.equal(sha(full.artifactText[k]),r.sha256[k])
assert.deepEqual(JSON.parse(full.artifactText.task),full.task)
assert.deepEqual(JSON.parse(full.artifactText.proof).slice(0,2),full.task.slice(0,2))
const normalized=sourceCertificate('PNat.lt_add_left')
assert.equal(normalized.sourceMatch.normalized,true);assert.deepEqual(normalized.sourceMatch.sourceTypeAxioms,['propext'])
assert.deepEqual(normalized.sourceMatch.savedTheoremAxioms,[]);assert.equal(normalized.sourceMatch.evidence.fresh_check_kind,'kernel_defeq_typed_let')
const pending=json('sources/scope-evidence.json').entries.find(e=>e.sourceKind==='theorem'&&e.paCertificate&&!e.paCertificate.exact_import)
if(pending)assert.throws(()=>sourceCertificate(pending.source),/no recorded exact Mathlib type match/)
assert.throws(()=>sourceCertificate('RiemannHypothesis'),/No unique verified exact/)
assert.throws(()=>sourceCertificate('../arbitrary'),/No unique verified exact/)
mkdirSync(here('.work'),{recursive:true});const root=mkdtempSync(here('.work','source-certificate-test-')),out=join(root,'exported')
try{
 const saved=exportSourceCertificate(name,out)
 for(const [file,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay'],['evidence.json','evidence']])
  assert.equal(readFileSync(join(out,file),'utf8'),full.artifactText[k],file+' bytes changed')
 const metadata=JSON.parse(readFileSync(join(out,'source-match.json'),'utf8'))
 assert.equal(metadata.name,name);assert.deepEqual(metadata.sourceMatch,full.sourceMatch);assert.deepEqual(metadata.receipt.sha256,r.sha256)
 assert.equal(saved.canonicalLibraryMembership,false);assert.throws(()=>exportSourceCertificate(name,out),/EEXIST/)
}finally{
 for(const file of ['task.json','proof.json','Replay.lean','evidence.json','source-match.json'])unlinkSync(join(out,file))
 rmdirSync(out);rmdirSync(root)
}
console.log('Recorded source certificates export exact PA artifacts and source-match metadata, preserve normalized dependencies separately, and reject pending/unknown sources and existing output directories.')
