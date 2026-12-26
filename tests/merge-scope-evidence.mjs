import assert from 'node:assert/strict'
import {json} from '../tools/environment.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {prepareSupplementalAppend,serializeScopeLedger} from '../tools/merge-scope-evidence.mjs'
const ledger=json('sources/scope-evidence.json'),catalog=loadCatalog()
const candidate=ledger.entries.find(e=>e.source==='Nat.isStrongDvdSequence_fib')
assert.ok(candidate)
const base={...ledger,entries:ledger.entries.filter(e=>e.source!==candidate.source)}
const result=prepareSupplementalAppend(catalog,base,[[candidate]])
assert.equal(result.merged.entries.length,ledger.entries.length)
assert.deepEqual(result.added,[candidate.source])
assert.deepEqual(result.merged.entries.at(-1),candidate)
const serialized=serializeScopeLedger(result.merged)
assert.deepEqual(JSON.parse(serialized),result.merged)
assert.equal(serialized.split('\n').filter(line=>line.startsWith('    {')).length,result.merged.entries.length)
assert.throws(()=>prepareSupplementalAppend(catalog,ledger,[[candidate]]),/Duplicate exact source/)
assert.throws(()=>prepareSupplementalAppend(catalog,base,[[candidate],[candidate]]),/Duplicate exact source/)
assert.throws(()=>prepareSupplementalAppend(catalog,base,[[candidate]],new Set([candidate.source])),/Duplicate exact source/)
assert.throws(()=>prepareSupplementalAppend(catalog,base,[[{...candidate,mathlibTypeAxioms:null}]]),/explicit raw dependencies/)
assert.throws(()=>prepareSupplementalAppend(catalog,base,[{...ledger,mathlibRevision:'wrong',entries:[candidate]}]),/Fragment Mathlib mismatch/)
console.log('Append-only exact fragment gate preserves existing bytes/records, audits every new source and rejects duplicate, pending, and mismatched pins; full release audit remains mandatory.')
