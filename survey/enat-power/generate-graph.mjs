import assert from 'node:assert/strict'
import {prepare} from '../../survey/compare.mjs'
import {targets} from '../../survey/targets.mjs'
import {json,save,sha} from '../../tools/environment.mjs'
const ids=['norm_pow_zero','norm_pow_one','norm_one_pow','norm_zero_pow']
const {pure,evidence,support}=prepare(targets(),ids)
const archived=json('sources/comparisons.json').declarations
for(const d of evidence.declarations)assert.deepEqual(d,archived.find(r=>r.id===d.id))
assert.deepEqual(support.map(r=>r.id),['power_total'])
save('survey/enat-power/NatPowerCertificates.lean',pure)
console.log('Reproducible stock PA power-graph support',sha(pure),'from',ids.join(','),'and power_total')

