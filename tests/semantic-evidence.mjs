import assert from 'node:assert/strict'
import {json} from '../tools/environment.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {semanticCoverage,validateSemanticRecord,validateOpaqueTraversal} from '../tools/semantic-evidence.mjs'
validateOpaqueTraversal('(c.value? true).map f')
validateOpaqueTraversal('(c.value? (allowOpaque := true)).map f')
assert.throws(()=>validateOpaqueTraversal('c.value?.map f'),/opaque theorem bodies/)
assert.throws(()=>validateOpaqueTraversal('(c.value? true).map f; c.value?.map g'),/opaque-skipping/)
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
for(const name of ['DyckWord.card_dyckWord_semilength_eq_catalan','Int.mem_divisorsAntidiag','Int.divisorsAntidiag_zero','Int.divisorsAntidiagonal_one','Int.divisorsAntidiagonal_two','Int.divisorsAntidiagonal_three','Int.divisorsAntidiagonal_four','Int.prodMk_mem_divisorsAntidiag','Int.swap_mem_divisorsAntidiag','Int.neg_mem_divisorsAntidiag','Int.divisorsAntidiag_natCast','Int.divisorsAntidiag_neg','Int.divisorsAntidiag_neg_natCast','Int.divisorsAntidiag_ofNat','Int.map_neg_divisorsAntidiag','Int.map_prodComm_divisorsAntidiag','Int.divisors_zero','Int.divisors_eq_empty','Int.divisors_one','Int.divisors_neg','Int.image_fst_divisorsAntidiag','Int.image_snd_divisorsAntidiag','Fintype.card_congr','Fintype.card_le_of_embedding','Fintype.card_le_of_injective','Fintype.card_le_of_surjective']){
 const row=rows.find(r=>r.name===name);assert.ok(row,name)
 assert.equal(row.countsTowardExactCoverage,false)
 assert.deepEqual(new Set(row.semanticEquivalenceAxioms),new Set(['propext','Quot.sound','Classical.choice']))
}
assert.deepEqual(semanticCoverage(catalog,new Set([first.name]),manifest).map(r=>r.name),rows.filter(r=>r.name!==first.name).map(r=>r.name))
assert.throws(()=>semanticCoverage(catalog,new Set(),{...manifest,entries:[...manifest.entries,manifest.entries[0]]}),/Duplicate semantic source/)
assert.throws(()=>validateSemanticRecord(catalog,{...manifest.entries[0],sha256:'0'.repeat(64)}),/artifact hash differs/)
assert.throws(()=>validateSemanticRecord(catalog,{...manifest.entries[0],path:'survey/../semantic-evidence.json'}),/Invalid semantic record path/)
console.log('Verified semantic evidence uses exact original source identities, explicit host dependencies, PA receipts and immutable fresh audit hashes; no exact coverage credit.')
