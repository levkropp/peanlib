// Research-only checked-stock receipt validation. This does not change the
// production historical pin or trust an unapproved checker revision.
import assert from 'node:assert/strict'
import {sha} from '../../../tools/environment.mjs'
import {exportPremise} from '../../../tools/premise.mjs'
import {conclusions,expectedLog} from '../../../tools/records.mjs'

export const historicalPin='eeb77c79c5cb80abfa709301af9cc02f0c346081'
export const researchCheckedPin='7470659aed1d47b803bc0f8935e942a853078b94'
export const checkedSchema='peanis/checked-pa/v1'
const outputOrder=['Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent','Replay.exportedNegative','Replay.exported']
const norm=s=>s.replaceAll('\r\n','\n')
export function reportCheckedReplay({id,revision,task,proof,raw,src,verification,preflight,standalone,historical}){
  assert.equal(revision,researchCheckedPin,'unapproved research checker revision')
  assert.equal(historical.peanis,historicalPin,'historical provenance changed')
  assert.equal(sha(task),historical.sha256.task,'wrong original task bytes')
  assert.equal(sha(proof),historical.sha256.proof,'wrong original proof bytes')
  const t=JSON.parse(task),d=JSON.parse(proof)
  assert.deepEqual(t,['pa',d[1],'?']);assert.equal(d.length,3);assert.equal(d[0],'pa')
  assert.equal(raw,src,'checked receipt is already standalone; no legacy suffix')
  assert.match(raw,/^-- Self-contained certificate-specific stock PA proof\. Use Lean 4\.33\.1\.\n-- Receipt schema peanis\/checked-pa\/v1:/)
  assert.ok(raw.endsWith('\nend Replay\n'))
  assert.deepEqual(raw.match(/^import .+$/gm),['import Lean.Elab.Command','import Lean.Util.CollectAxioms','import Std.Data.HashMap'])
  assert.doesNotMatch(raw,/\b(?:sorry|admit|native_decide|Classical\.choice)\b|^\s*axiom\s/m)
  assert.equal([...raw.matchAll(/^run_cmd PeanisMeta\.Checked\.install .+$/gm)].length,1)
  assert.equal(verification.receiptSchema,checkedSchema)
  assert.equal(verification.engine,'certificate-stock')
  assert.equal(verification.emitCommand,'emit-checked')
  for(const key of ['ok','kernel','verifiedBool','taskPinned'])assert.equal(verification[key],true,key)
  assert.deepEqual(verification.checked,preflight,'separate preflight must agree')
  assert.equal(preflight.ok,true);assert.equal(preflight.theory,'pa');assert.deepEqual(preflight.issues,[])
  assert.ok(Array.isArray(preflight.goal)&&Array.isArray(preflight.imports))
  assert.deepEqual(verification.normalizedGoal,preflight.goal)
  assert.equal(verification.stderr,'')
  assert.equal(norm(verification.stdout),expectedLog(outputOrder),'exact six CLI lines required')
  assert.equal(norm(standalone),expectedLog(outputOrder),'exact six independent standalone lines required')
  return {id,receiptSchema:checkedSchema,peanis:revision,lean:'4.33.1',theory:'pa',historicalPeanis:historical.peanis,
    sha256:{task:sha(task),proof:sha(proof),emit:sha(raw),replay:sha(src)},zeroAxiomDeclarations:conclusions(),
    ordinaryExportPremise:exportPremise(raw),standalone:norm(standalone),verification:{...verification,stdout:norm(verification.stdout)}}
}
export function validateCheckedRecord(record,args){assert.deepEqual(record,reportCheckedReplay(args),'stale checked research receipt');return record}

