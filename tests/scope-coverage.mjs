import assert from 'node:assert/strict'
import {loadCatalog} from '../survey/catalog.mjs'
import {supplementalCoverage,combinedCoverage} from '../tools/scope-coverage.mjs'
import {json} from '../tools/environment.mjs'
import {floorPercent,inventory,lookup} from '../tools/progress.mjs'
const catalog=loadCatalog(), empty=new Map(), ledger=json('sources/scope-evidence.json')
const base=supplementalCoverage(catalog,empty,empty,ledger),first=base.exact[0]
assert.ok(first,'The evidence ledger must have a checked supplemental port')
// Promoting a source name into the canonical ledger grows the grammar count,
// never the combined count: a theorem is one source slot.
const promoted=supplementalCoverage(catalog,new Map([[first.name,{}]]),empty,ledger)
assert.equal(1+promoted.exact.length,base.exact.length)
// An accepted arithmetic PA proof with no exact type check is not source credit.
const pending=structuredClone(ledger),e=pending.entries.find(r=>r.source===first.name)
delete e.paCertificate.exact_import
const unported=supplementalCoverage(catalog,empty,empty,pending)
assert.equal(unported.exact.length,base.exact.length-1)
assert.equal(unported.pending.length,base.pending.length+1)
// Canonical PA-only translation remains as a receipt, not as a pending source
// when supplementary evidence proves the exact original type.
const priorTranslation=new Map([[first.name,'prior-PA-certificate']])
const sameTarget=new Map([[first.name,{}]])
const pendingFirst=supplementalCoverage(catalog,empty,priorTranslation,pending)
assert.ok(!pendingFirst.pending.some(r=>r.name===first.name),'Canonical PA-only already represents this pending source')
const afterExact=supplementalCoverage(catalog,empty,priorTranslation,ledger)
assert.ok(afterExact.exact.some(r=>r.name===first.name),'Supplemental exact proof must remain visible')
const before=combinedCoverage(sameTarget,empty,priorTranslation,pendingFirst)
const after=combinedCoverage(sameTarget,empty,priorTranslation,afterExact)
assert.equal(after.totalVerified,before.totalVerified+1)
assert.equal(after.totalAwaitingMatch,before.totalAwaitingMatch-1)
assert.equal(after.totalDirectAwaitingProof,0)
assert.equal(priorTranslation.get(first.name),'prior-PA-certificate')
assert.equal(combinedCoverage(sameTarget,empty,empty,unported).totalDirectAwaitingProof,0)
const data=inventory(),{summary}=data
for(const port of data.supplemental.exact){const hit=lookup(data,port.name);assert.equal(hit.state,'verified');assert.equal(hit.supplemental,true);assert.deepEqual(hit.exact.axioms,[]);assert.equal(hit.exact.freshImport,true)}
assert.equal(summary.totalVerified,summary.verified+summary.supplementalExact)
assert.equal(summary.globalFloorPercent,floorPercent(summary.totalVerified,summary.total))
assert.equal(summary.recognizedPercent,floorPercent(summary.verified,summary.recognized))
assert.equal(summary.totalAwaitingMatch,summary.paOnly+summary.supplementalAwaitingMatch-data.supplemental.exact.filter(r=>data.translated.has(r.name)).length)
assert.deepEqual(combinedCoverage(data.all,data.compared,data.translated,data.supplemental),{totalVerified:summary.totalVerified,totalAwaitingMatch:summary.totalAwaitingMatch,totalDirectAwaitingProof:summary.totalDirectAwaitingProof})
console.log('Supplementary promotion deduplicates; unported PA proof earns no exact-match credit; global and grammar metrics are independent.')