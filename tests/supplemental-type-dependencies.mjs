import assert from 'node:assert/strict'
import {checkAuditedSourceType,selectedSupplementalTypes,sourceTypeBatches} from '../survey/supplemental-type-dependencies.mjs'
const direct={source:'Example.direct',sourceKind:'theorem',paCertificate:{exact_import:{}}}
assert.deepEqual(checkAuditedSourceType(direct,[]),[])
assert.throws(()=>checkAuditedSourceType(direct,[],{requireExplicit:true}),/missing explicit/)
assert.throws(()=>checkAuditedSourceType(direct,['propext']),/dependency mismatch/)
const explicit=structuredClone(direct);explicit.mathlibTypeAxioms=[];explicit.paCertificate.exact_import.source_type_axioms=[]
assert.deepEqual(checkAuditedSourceType(explicit,[],{requireExplicit:true}),[])
explicit.mathlibTypeAxioms=['propext'];explicit.paCertificate.exact_import.source_type_axioms=['propext']
assert.throws(()=>checkAuditedSourceType(explicit,['propext'],{requireExplicit:true}),/require normalized/)
const normalized=structuredClone(explicit)
normalized.normalized=true;normalized.paCertificate.exact_import.normalized=true
normalized.paCertificate.exact_import.fresh_check_kind='kernel_defeq_typed_let'
assert.deepEqual(checkAuditedSourceType(normalized,['propext'],{requireExplicit:true}),['propext'])
assert.throws(()=>checkAuditedSourceType(normalized,['propext','Quot.sound']),/dependency mismatch/)
assert.throws(()=>checkAuditedSourceType(normalized,['propext','propext']),/duplicate/)
const malformed=structuredClone(normalized);delete malformed.paCertificate.exact_import.source_type_axioms
assert.throws(()=>checkAuditedSourceType(malformed,['propext']),/exact metadata source type dependency mismatch/)
const catalog={manifest:{revision:'pin'},files:new Map([['A',{path:'A',decls:[['Example.direct',1,'t'],['Example.other',2,'d']]}]])}
const ledger={mathlibRevision:'pin',leanVersion:'4.33.1',entries:[direct]}
assert.equal(selectedSupplementalTypes(catalog,ledger,['Example.direct']).all.size,1)
assert.throws(()=>selectedSupplementalTypes(catalog,ledger,['Example.other']),/Unknown/)
assert.throws(()=>selectedSupplementalTypes(catalog,ledger,['Example.direct','Example.direct']),/Repeated/)
assert.throws(()=>selectedSupplementalTypes(catalog,{...ledger,mathlibRevision:'wrong'},[]),/not pinned/)
const large=new Map(Array.from({length:1201},(_,i)=>['Example.t'+i,{name:'Example.t'+i,path:'A'}]))
const parts=sourceTypeBatches(large)
assert.deepEqual(parts.map(p=>p.size),[600,600,1])
assert.deepEqual(parts.flatMap(p=>[...p.keys()]),[...large.keys()])
assert.throws(()=>sourceTypeBatches(large,0),/Invalid/)
assert.throws(()=>sourceTypeBatches(new Map()),/Empty/)
console.log('Supplemental source-type release gate verifies actual metadata agreement, legacy clean types, explicit rollout flags, normalized mode, and pinned unique names.')
