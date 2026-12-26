import assert from 'node:assert/strict'
import {json,read,sha} from '../tools/environment.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {validateUnindexedLandmarks} from '../tools/unindexed-landmarks.mjs'
const catalog=loadCatalog(),registry=json('sources/landmarks.json'),r=json('sources/unindexed-landmark-evidence.json')
const row=r.entries[0],m=json(row.candidate_path),out=validateUnindexedLandmarks(registry,catalog,r)
assert.equal(out.get('70').sourceIndexCredit,0)
assert.equal(out.get('70').sourceMatchVerified,true)
const altered=(f)=>{const x=structuredClone(m);f(x);const s=JSON.stringify(x)+'\n';return validateUnindexedLandmarks(registry,catalog,{...r,entries:[{...row,candidate_sha256:sha(s)}]},{readText:p=>p===row.candidate_path?s:read(p)})}
assert.throws(()=>altered(m=>m.sourceIndexCredit=1),/must not receive global coverage credit/)
assert.throws(()=>altered(m=>m.archiveSourceFreshVerified=true),/cannot claim the original source match/)
assert.throws(()=>altered(m=>m.targetFormula=['=',0,0]))
assert.throws(()=>altered(m=>m.sourceDeclarations=['Nat.exists_prime_lt_and_le_two_mul']),/source does not match/)
assert.throws(()=>validateUnindexedLandmarks(registry,catalog,{...r,entries:[{...row,stock_log_sha256:'0'.repeat(64)}]}),/artifact hash differs/)
assert.throws(()=>validateUnindexedLandmarks(registry,catalog,{...r,entries:[{...row,landmarkId:'98'}]}),/source does not match/)
assert.throws(()=>validateUnindexedLandmarks(registry,catalog,{...r,entries:[row,row]}),/Duplicate/)
const incomplete=structuredClone(r);delete incomplete.entries[0].sourceGate;assert.equal(validateUnindexedLandmarks(registry,catalog,incomplete).get('70').sourceMatchVerified,false)
const fakeGate=structuredClone(r);fakeGate.entries[0].sourceGate.sourceAudits[0].sourceTypeAxioms=[];assert.throws(()=>validateUnindexedLandmarks(registry,catalog,fakeGate),/Fresh original Archive audit differs/)
const forgedNative=structuredClone(r);forgedNative.entries[0].sourceGate.artifacts['EulerNativeExact.lean'].sha256='0'.repeat(64);assert.throws(()=>validateUnindexedLandmarks(registry,catalog,forgedNative),/artifact hash differs/)
console.log('Closed unindexed PA landmark validated without exact source credit; tampered evidence, wrong formulas and source-match claims rejected.')
const triangle=r.entries.find(x=>x.landmarkId==='42');assert.ok(triangle)
const tr=out.get('42');assert.equal(tr.sourceIndexCredit,0);assert.equal(tr.sourceMatchVerified,false);assert.equal(tr.sourceSemanticVerified,true)
assert.deepEqual(tr.semanticEquivalenceAxioms,['propext','Classical.choice','Quot.sound'])
const triangleOnly=f=>{const q=structuredClone(triangle);f(q);return validateUnindexedLandmarks(registry,catalog,{...r,entries:[q]})}
assert.throws(()=>triangleOnly(q=>q.sourceGate.source_git_blob='0'.repeat(40)),/Pinned Archive Git blob differs/)
assert.throws(()=>triangleOnly(q=>q.sourceGate.sourceAudits[0].codedAxioms=['Classical.choice']),/Incorrect or incomplete semantic source audit/)
assert.throws(()=>triangleOnly(q=>q.sourceGate.sourceAudits[0].savedAxioms=[]),/Incorrect or incomplete semantic source audit/)
assert.throws(()=>triangleOnly(q=>q.sourceGate.artifacts['TriangleArchiveFresh.log'].sha256='0'.repeat(64)),/artifact hash differs/)
const noGate=triangleOnly(q=>delete q.sourceGate).get('42');assert.equal(noGate.sourceSemanticVerified,false);assert.equal(noGate.sourceIndexCredit,0)
console.log('Complete unindexed rational reciprocal-triangle equivalence is independently labeled without exact source credit; altered archive bytes and hidden host axioms rejected.')
