import assert from 'node:assert/strict'
import {read,json,pin,checkedPin,combinedPin,sha} from '../tools/environment.mjs'
import {reportReplay,assertReceiptRevision,checkedSchema} from '../tools/records.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import {createReceiptIndex} from '../tools/receipt-index.mjs'
import {loadSourceCertificate} from '../tools/source-certificate.mjs'
const oldDir='survey/nat-rootlane-bits/evidence/struct_ea79627a2fa88d0f/'
const research='survey/kernel-crosscheck/refinement-m23-certificate-stock/'
const versioned='survey/dedicated-checker/v002-stock-receipt/'
const task=read(oldDir+'task.json'),proof=read(oldDir+'proof.json'),src=read(research+'PilotReplay.lean')
const old=json(oldDir+'evidence.json'),r=json(versioned+'evidence.json')
assert.equal(old.peanis,pin)
assert.equal(r.peanis,checkedPin)
assert.equal(r.receiptSchema,checkedSchema)
assert.notEqual(r.peanis,old.peanis)
assert.equal(r.sha256.task,old.sha256.task);assert.equal(r.sha256.proof,old.sha256.proof)
assert.equal(r.sha256.replay,sha(src))
assert.deepEqual(reportReplay(r.id,task,proof,src,src,r.verification,r.standalone),r)
assertReceiptRevision(r);assertReceiptRevision(old)
for(const mutate of [v=>v.checkerRevision=pin,v=>v.verifiedBool=false,v=>v.verificationSource='unverified',v=>v.taskPinned=false,v=>v.preflight.issues=['changed'],v=>v.normalizedGoal=['bot'],v=>v.stdout+='surprise\n',v=>v.receiptSchema='peanis/direct-pa/v1']){
 const v=structuredClone(r.verification);mutate(v);assert.throws(()=>reportReplay(r.id,task,proof,src,src,v,r.standalone))
}
assert.throws(()=>reportReplay(r.id,task,proof,src,src,r.verification,r.standalone.replace("'Replay.verified' does not depend on any axioms\n",'')))
assert.throws(()=>reportReplay(r.id,task,proof,src,src+'\n',r.verification,r.standalone))
assert.throws(()=>reportReplay(r.id,task,proof,read(oldDir+'Replay.lean'),read(oldDir+'Replay.lean'),r.verification,r.standalone))
assert.throws(()=>assertReceiptRevision({...r,peanis:pin}))
const ledger=json('sources/scope-evidence.json')
const names=['Nat.bit_mod_two','Nat.bodd_bit'], originals=ledger.entries.filter(e=>names.includes(e.source))
assert.equal(originals.length,2)
const checked=structuredClone(originals)
for(const entry of checked){
 const c=entry.paCertificate
 Object.assign(c,{task_path:oldDir+'task.json',proof_path:oldDir+'proof.json',replay_path:research+'PilotReplay.lean',evidence_path:versioned+'evidence.json',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay})
}
const catalog=loadCatalog()
assert.equal(supplementalCoverage(catalog,new Map(),new Map(),{...ledger,entries:checked}).exact.length,2)
const both=createReceiptIndex({canonicalIds:[],ledger:{...ledger,entries:[originals[0],checked[1]]}}).lookup(task,{artifacts:true})
assert.equal(both.receipts.length,2)
assert.deepEqual(new Set(both.receipts.map(e=>e.peanis)),new Set([pin,checkedPin]))
assert.equal(both.ambiguousProofLineage,true)
assert.ok(both.receipts.every(e=>e.exactSourceCredit===false))
assert.deepEqual(ledger.entries.filter(e=>names.includes(e.source)),originals)
const newSource='Nat.isStrongDvdSequence_fib'
const fresh=loadSourceCertificate(newSource),m=fresh.metadata
assert.equal(m.peanis,checkedPin)
assert.equal(m.receipt.receiptSchema,checkedSchema)
assert.equal(m.state,'verified')
assert.equal(m.recordedExactSourceMatch,true)
assert.equal(m.sourceMatch.normalized,false)
assert.deepEqual(m.sourceMatch.sourceTypeAxioms,[])
assert.deepEqual(m.sourceMatch.savedTheoremAxioms,[])
assert.deepEqual(m.sourceMatch.additionalPremises,[])
assert.ok(m.sourceMatch.bridgeDependencies.some(d=>d.path.endsWith('/FibTotalLegacy.lean')))
assert.equal(m.receipt.sha256.task,sha(fresh.artifactText.task))
assert.equal(m.receipt.sha256.proof,sha(fresh.artifactText.proof))
assert.equal(m.receipt.sha256.replay,sha(fresh.artifactText.replay))
console.log('Dual stock receipt schemas bind exact approved checker revisions, preserve historic proof lineages and reject tampering; actual new checked source certificate remains exportable.')
const oldOddDir='survey/checked-odd-square-cohort/evidence/'
const oldOdd=json(oldOddDir+'evidence.json'),v3Path='survey/dedicated-checker/v003-combined-receipt/evidence.json',v3=json(v3Path)
const oddTask=read(oldOddDir+'task.json'),oddProof=read(oldOddDir+'proof.json'),oddReplay=read(oldOddDir+'Replay.lean')
assert.equal(oldOdd.peanis,checkedPin)
assert.equal(v3.peanis,combinedPin)
assert.equal(v3.verification.producerCommand,'verify-emit-checked')
assert.deepEqual(v3.sha256,oldOdd.sha256)
assert.deepEqual(reportReplay(v3.id,oddTask,oddProof,oddReplay,oddReplay,v3.verification,v3.standalone),v3)
assert.throws(()=>reportReplay(v3.id,oddTask,oddProof,oddReplay,oddReplay,{...v3.verification,checkerRevision:checkedPin},v3.standalone))
assert.throws(()=>reportReplay(v3.id,oddTask,oddProof,oddReplay,oddReplay,{...v3.verification,producerCommand:'verify-checked'},v3.standalone))
const pair=ledger.entries.filter(e=>['Int.sq_mod_four_eq_one_of_odd','Int.eight_dvd_sq_sub_one_of_odd'].includes(e.source))
assert.equal(pair.length,2)
const combined=structuredClone(pair[1]);combined.paCertificate.evidence_path=v3Path
assert.equal(supplementalCoverage(catalog,new Map(),new Map(),{...ledger,entries:[combined]}).exact.length,1)
const versions=createReceiptIndex({canonicalIds:[],ledger:{...ledger,entries:[pair[0],combined]}}).lookup(oddTask,{artifacts:true})
assert.equal(versions.receipts.length,2)
assert.deepEqual(new Set(versions.receipts.map(e=>e.peanis)),new Set([checkedPin,combinedPin]))
assert.equal(versions.proofLineageCount,1)
assert.equal(versions.ambiguousProofLineage,false)
console.log('Combined stock v0.0.3 receipt preserves original proof bytes, its actual checker pin and separate command provenance; no added source credit.')

const newCombined=loadSourceCertificate('Nat.prod_fermatNumber')
assert.equal(newCombined.metadata.peanis,combinedPin)
assert.equal(newCombined.metadata.receipt.receiptSchema,checkedSchema)
assert.equal(JSON.parse(newCombined.artifactText.evidence).verification.producerCommand,'verify-emit-checked')
assert.equal(newCombined.metadata.sourceMatch.normalized,true)
assert.deepEqual(newCombined.metadata.sourceMatch.savedTheoremAxioms,[])
assert.deepEqual(newCombined.metadata.sourceMatch.additionalPremises,[])
assert.equal(newCombined.metadata.recordedExactSourceMatch,true)
console.log('Genuinely new Fermat source theorem exports with official v0.0.3 receipt provenance.')
