import { readdirSync,writeFileSync } from 'node:fs'
import {json,here,pretty} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import assert from 'node:assert/strict'
const dir='survey/finite-data/list-fold-more/'
const offset=process.argv.includes('--offset');
const entries=readdirSync(here(dir)).filter(f=>f.startsWith('evidence-fragment-')&&f.endsWith('.json')).filter(f=>!offset||['evidence-fragment-head_tail_sum.json','evidence-fragment-head_le_sum.json','evidence-fragment-tail_sum.json'].includes(f)).map(f=>json(dir+f))
assert.equal(entries.length,offset?3:5)
const ledger=json('sources/scope-evidence.json'),catalog=loadCatalog(),empty=new Map()
const old=supplementalCoverage(catalog,empty,empty,ledger)
const fragment={schemaVersion:ledger.schemaVersion,mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,entries}
const existing=new Map(ledger.entries.map(e=>[e.source,e])); assert.equal(existing.size,ledger.entries.length)
const fresh=entries.filter(e=>{const before=existing.get(e.source);if(!before)return true;assert.deepEqual(e,before,`Conflicting evidence for ${e.source}`);return false})
const merged=supplementalCoverage(catalog,empty,empty,{...ledger,entries:[...ledger.entries,...fresh]})
assert.equal(merged.exact.length,old.exact.length+fresh.length)
assert.deepEqual(merged.pending,old.pending)
writeFileSync(here(dir+(offset?'offset-fragment.json':'evidence-fragment.json')),pretty(fragment))
console.log(`Coverage parser accepts ${entries.length} verified arbitrary fold slots (${fresh.length} new); ${old.exact.length} -> ${merged.exact.length} supplementary exact.`)


