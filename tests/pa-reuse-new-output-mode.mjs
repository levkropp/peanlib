import assert from 'node:assert/strict';
import {parseImport,freshReceiptRoute,assertFreshReceiptMode,loadImport} from '../tools/pa-reuse-entry.mjs'
import {pin,combinedPin} from '../tools/environment.mjs'
import {assertReceiptRevision,checkedSchema} from '../tools/records.mjs'
import {readFileSync} from 'node:fs'
import {join} from 'node:path'
const checked={receiptMode:'checked',checkerRevision:combinedPin},legacy={receiptMode:'legacy'}
assert.deepEqual(freshReceiptRoute(null,true),checked);assert.deepEqual(freshReceiptRoute(null,false),legacy)
assert.deepEqual(freshReceiptRoute('legacy',true),legacy);assert.deepEqual(freshReceiptRoute('legacy',false),legacy)
assert.deepEqual(freshReceiptRoute('checked',true),checked);assert.throws(()=>freshReceiptRoute('checked',false))
assert.throws(()=>freshReceiptRoute('auto',true));assert.throws(()=>parseImport(['Test','fresh','--new-proof-receipt','auto']))
assert.throws(()=>parseImport(['Test','fresh','--new-proof-receipt','legacy','--new-proof-receipt','checked']))
assert.throws(()=>parseImport(['Test','fresh','--new-proof-receipt']))
const opts=parseImport(['Test','fresh','--new-proof-receipt','legacy','--plan']);assert.equal(opts.newProofReceipt,'legacy');assert.equal(opts.planOnly,true)
const six=['Replay.exportedNegative','Replay.exported','Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent']
const common={verification:{ok:true,kernel:true},standalone:'guard-only fixture, not a verified receipt',zeroAxiomDeclarations:six},oldChecked={...common,receiptSchema:checkedSchema,peanis:combinedPin},newLegacy={...common,peanis:pin}
assert.doesNotThrow(()=>assertFreshReceiptMode(oldChecked,'checked'));assert.doesNotThrow(()=>assertFreshReceiptMode(newLegacy,'legacy'))
assert.throws(()=>assertFreshReceiptMode(oldChecked,'legacy'));assert.throws(()=>assertFreshReceiptMode(newLegacy,'checked'))
assert.throws(()=>assertFreshReceiptMode({...oldChecked,zeroAxiomDeclarations:six.slice(1)},'checked'))
assert.throws(()=>assertFreshReceiptMode({...newLegacy,verification:{ok:false,kernel:false}},'legacy'))
assert.throws(()=>assertReceiptRevision({...oldChecked,peanis:pin},'Historical input'))
assert.throws(()=>assertReceiptRevision({...oldChecked,receiptSchema:undefined},'Historical input'))
if(process.argv[2]){
 const out=process.argv[2],prior=loadImport(join(out,'local')).manifest;assert.equal(prior.proofReceiptSchema,checkedSchema);assert.equal(prior.checkerRevision,combinedPin)
 assert.equal(prior.originalSourceReceiptSchema,checkedSchema);assert.doesNotThrow(()=>loadImport(join(out,'direct')));assert.doesNotThrow(()=>loadImport(join(out,'semantic')))
 const actualLegacy=JSON.parse(readFileSync(join(out,'new-result/evidence.json'),'utf8'));assert.doesNotThrow(()=>assertFreshReceiptMode(actualLegacy,'legacy'));assert.throws(()=>assertFreshReceiptMode(actualLegacy,'checked'))
}
console.log('Explicit fresh output mode/parser, original receipt pin guard, six-axiom gate, optional actual prior packages PASS (source-only; no new stock)')
