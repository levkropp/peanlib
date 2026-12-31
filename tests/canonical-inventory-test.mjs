// A named canonical module consumes only the fully checked canonical view.
// Whole-inventory commands continue auditing all supplemental/semantic records.
import assert from 'node:assert/strict'
import {inventory,canonicalInventory} from '../tools/progress.mjs'
import {selectRows,makeSources} from '../tools/module.mjs'
const full=inventory()
const canonical=canonicalInventory()
for(const key of ['catalog','all','compared','translated','typeAxioms'])
  assert.deepEqual(canonical[key],full[key],key)
for(const names of [['Nat.odd_iff'],['Nat.prime_two','Nat.dist_comm'],
                    ['Nat.totient_two','Nat.multichoose_one_right']]){
  const a=selectRows(names,undefined,full),b=selectRows(names,undefined,canonical)
  assert.deepEqual(a,b)
  assert.deepEqual(makeSources(a),makeSources(b))
}
assert.throws(()=>selectRows(['__not_a_peanlib_lemma__'],undefined,canonical),/Unknown or unverified PA lemma/)
console.log('Canonical inventory retains all canonical checks and generates identical selected module sources.')
