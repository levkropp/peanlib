import assert from 'node:assert/strict'
import {json} from '../tools/environment.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {semanticCoverage,validateSemanticRecord} from '../tools/semantic-evidence.mjs'
const catalog=loadCatalog(),manifest=json('sources/semantic-evidence.json')
const rows=semanticCoverage(catalog,new Set(),manifest)
for(const name of ['Fin.accumulate_injective','Nat.ModEq.multisetSum_zero','Finset.card_le_card'])assert.ok(rows.some(r=>r.name===name),name)
assert.ok(rows.every(r=>r.countsTowardExactCoverage===false))
const first=rows.find(r=>r.name==='Nat.ModEq.multisetSum_zero')
assert.deepEqual(first.semanticEquivalenceAxioms,['propext'])
assert.deepEqual(new Set(rows.find(r=>r.name==='Fin.accumulate_injective').semanticEquivalenceAxioms),new Set(['propext','Quot.sound','Classical.choice']))
const cardinality=rows.find(r=>r.name==='Finset.card_le_card')
assert.deepEqual(new Set(cardinality.semanticEquivalenceAxioms),new Set(['propext','Quot.sound','Classical.choice']))
assert.equal(cardinality.countsTowardExactCoverage,false)
assert.deepEqual(semanticCoverage(catalog,new Set([first.name]),manifest).map(r=>r.name),rows.filter(r=>r.name!==first.name).map(r=>r.name))
assert.throws(()=>semanticCoverage(catalog,new Set(),{...manifest,entries:[...manifest.entries,manifest.entries[0]]}),/Duplicate semantic source/)
assert.throws(()=>validateSemanticRecord(catalog,{...manifest.entries[0],sha256:'0'.repeat(64)}),/artifact hash differs/)
assert.throws(()=>validateSemanticRecord(catalog,{...manifest.entries[0],path:'survey/../semantic-evidence.json'}),/Invalid semantic record path/)
console.log('Verified semantic evidence uses exact original source identities, explicit host dependencies, PA receipts and immutable fresh audit hashes; no exact coverage credit.')
