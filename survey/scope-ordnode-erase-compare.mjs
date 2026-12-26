import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeOptimized','ScopeOrdnodeErase']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodePA\n'
const c=(source,proof)=>['ordnode_erase_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.balance_sz_dual',`intro α l r h
exact balanceSzDualPA ${R} h`),
c('Ordnode.dual_eraseMin',`intro α t
exact dualEraseMinPA ${R} t`),
c('Ordnode.dual_eraseMax',`intro α t
exact dualEraseMaxPA ${R} t`)
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_size_82c453a5c87afa54',cohort:'ordnode-erase',sharedReceipt:'ordnode-size',host,cases,description:'Actual native finite cached-size balanced ordered binary tree records. First-order PA node size graph transport, positivity/zero, balance ratio delta=3 and monotonicity, left/right/double rotation size laws, verified structural symmetry and native recursive tree size.'})
