import assert from 'node:assert/strict'
import {validateSupplementalAppend} from './candidate/supplemental-append-audit.mjs'
const old={source:'old',value:1},next={source:'next',value:2},ledger={entries:[old]}
let calls=[]
function coverage(c,x,y,l){calls.push(l.entries.map(e=>e.source));return {exact:l.entries.map(e=>({name:e.source})),pending:[]}}
const legacy=validateSupplementalAppend({catalog:null,ledger,entries:[next],coverage})
assert.deepEqual(calls,[['old'],['old','next']])
calls=[]
const opt=validateSupplementalAppend({catalog:null,ledger,entries:[next],coverage,incremental:true})
assert.deepEqual(calls,[['old'],['next']])
assert.deepEqual(opt.combined,legacy.combined)
calls=[]
const noNew=validateSupplementalAppend({catalog:null,ledger,entries:[old],coverage,incremental:true})
assert.deepEqual(calls,[['old']]);assert.deepEqual(noNew.fresh,[])
assert.throws(()=>validateSupplementalAppend({catalog:null,ledger,entries:[{...old,value:3}],coverage,incremental:true}))
console.log('default full merged audit, optional disjoint actual validator, no-new full base, changed existing refusal passed')
