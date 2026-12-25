// Validate the self-contained Scalar factor-list extensionality and valuation multiplicity receipts; each normalized comparison
// includes a fresh kernel type-conversion/typed-let and raw axiom audit.
import {readdirSync,writeFileSync} from 'node:fs'
import {here,json,pretty} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import assert from 'node:assert/strict'
const dir='survey/finite-data/primefactors-scalar-ext/',partial=process.argv.includes('--partial')
const entries=readdirSync(here(dir)).filter(f=>f.startsWith('evidence-fragment-')&&f.endsWith('.json')).map(f=>json(dir+f))
assert.ok(partial?entries.length>0:entries.length===3)
assert.ok(entries.length<=3)
const ledger=json('sources/scope-evidence.json'),catalog=loadCatalog(),empty=new Map()
const base=supplementalCoverage(catalog,empty,empty,ledger),existing=new Map(ledger.entries.map(e=>[e.source,e]))
assert.equal(existing.size,ledger.entries.length)
const fresh=entries.filter(e=>{const prev=existing.get(e.source);if(!prev)return true;assert.deepEqual(prev,e,'conflicting evidence '+e.source);return false})
const merged=supplementalCoverage(catalog,empty,empty,{...ledger,entries:[...ledger.entries,...fresh]})
assert.equal(merged.exact.length,base.exact.length+fresh.length)
assert.deepEqual(merged.pending,base.pending)
writeFileSync(here(dir+(partial?'partial-fragment.json':'evidence-fragment.json')),pretty({schemaVersion:ledger.schemaVersion,mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,entries}))
console.log(`Coverage parser accepts ${entries.length} Scalar factor-list extensionality and valuation multiplicity trace exact slots (${fresh.length} new); ${base.exact.length} -> ${merged.exact.length} supplementary exact.`)

