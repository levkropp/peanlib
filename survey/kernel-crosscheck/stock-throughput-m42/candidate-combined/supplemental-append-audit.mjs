import assert from 'node:assert/strict'

// Same full validation of existing ledger as before; optional disjoint
// append checks only the additional rows after that actual full audit.
// No persistent cache. For worker fragment generation only; publication
// still performs its independent full actual merged-ledger audit.
export function validateSupplementalAppend({catalog,ledger,entries,coverage,incremental=false}){
 assert.equal(typeof coverage,'function')
 assert.ok(Array.isArray(entries)&&new Set(entries.map(e=>e.source)).size===entries.length,
   'Duplicate proposed supplemental source')
 const empty=new Map()
 const base=coverage(catalog,empty,empty,ledger)
 const existing=new Map(ledger.entries.map(e=>[e.source,e]))
 const fresh=entries.filter(e=>{
  const prev=existing.get(e.source)
  if(prev){assert.deepEqual(prev,e);return false}
  return true
 })
 if(!incremental){
  const merged=coverage(catalog,empty,empty,{...ledger,entries:[...ledger.entries,...fresh]})
  assert.equal(merged.exact.length,base.exact.length+fresh.length)
  assert.deepEqual(merged.pending,base.pending)
  return {fresh,base,combined:merged}
 }
 // Every new name is disjoint from the *entire* old ledger, not just exact.
 // All fresh artifacts undergo precisely the normal supplementalCoverage
 // validation. The full base was just validated, no writes between passes.
 if(!fresh.length)return {fresh,base,combined:base}
 const names=new Set(fresh.map(e=>e.source))
 assert.ok(names.size===fresh.length&&fresh.every(e=>!existing.has(e.source)),'Non-disjoint supplemental append')
 const added=coverage(catalog,empty,empty,{...ledger,entries:fresh})
 assert.equal(added.exact.length,fresh.length,'Additional source missing exact audit')
 assert.deepEqual(added.pending,[],'Fresh append contains pending/unmatched source')
 assert.deepEqual(new Set(added.exact.map(e=>e.name)),names,'Additional source identity mismatch')
 return {fresh,base,combined:{exact:[...base.exact,...added.exact],pending:base.pending}}
}
