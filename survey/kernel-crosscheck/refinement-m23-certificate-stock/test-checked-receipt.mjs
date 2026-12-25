import assert from 'node:assert/strict'
import {read,json,save,pretty} from '../../../tools/environment.mjs'
import {reportReplay} from '../../../tools/records.mjs'
import {reportCheckedReplay,validateCheckedRecord,researchCheckedPin} from './checked-receipt.mjs'
const dir='.work/checked-provenance-pilot'
const old=dir+'/legacy/',fresh=dir+'/checked/'
const historical=json(old+'evidence.json')
const task=read(old+'task.json'),proof=read(old+'proof.json')
const oldRaw=read(old+'emit.lean'),oldSrc=read(old+'Replay.lean')
const oldEvidence=reportReplay(historical.id,task,proof,oldRaw,oldSrc,json(old+'verify.json'),read(old+'standalone.log'))
assert.deepEqual(oldEvidence,historical,'legacy receipt must remain unchanged')
const args={id:historical.id,revision:researchCheckedPin,task,proof,raw:read(fresh+'emit.lean'),src:read(fresh+'Replay.lean'),
 verification:json(fresh+'verify.json'),preflight:json(fresh+'check.json'),standalone:read(fresh+'standalone.log'),historical}
const r=reportCheckedReplay(args)
assert.equal(r.peanis,researchCheckedPin)
assert.notEqual(r.peanis,historical.peanis)
assert.equal(r.sha256.task,historical.sha256.task)
assert.equal(r.sha256.proof,historical.sha256.proof)
assert.notEqual(r.sha256.replay,historical.sha256.replay)
assert.deepEqual(r.zeroAxiomDeclarations,historical.zeroAxiomDeclarations)
assert.equal(r.ordinaryExportPremise,historical.ordinaryExportPremise)
validateCheckedRecord(r,args)
for(const mutation of [
 a=>a.revision=historical.peanis,
 a=>a.verification.receiptSchema='peanis/legacy/v0',
 a=>a.verification.engine='direct-stock',
 a=>a.verification.verifiedBool=false,
 a=>a.verification.taskPinned=false,
 a=>a.verification.normalizedGoal=['bot'],
 a=>a.verification.stdout+='extra\n',
 a=>a.standalone=a.standalone.replace("'Replay.verified' does not depend on any axioms\n",''),
 a=>a.proof+=' ',
 a=>a.task+=' ',
 a=>a.src=oldSrc,
 a=>{a.raw=a.raw.replace('import Std.Data.HashMap','import Mathlib');a.src=a.raw},
]){const a=structuredClone(args);mutation(a);assert.throws(()=>reportCheckedReplay(a))}
const changed=structuredClone(r);changed.sha256.replay='0'.repeat(64)
assert.throws(()=>validateCheckedRecord(changed,args))
save(fresh+'research-receipt.json',pretty(r))
console.log('Legacy receipt unchanged; distinct approved research pin, all six theorem output audits, 13 mutation failures.')

