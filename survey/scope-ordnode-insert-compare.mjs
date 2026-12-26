import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeOptimized','ScopeOrdnodeInsert']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodePA\n'
const c=(source,proof)=>['ordnode_insert_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[c('Ordnode.dual_insert',`intro α order total inst x t
exact dualInsertPA ${R} x t`)]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_size_82c453a5c87afa54',cohort:'ordnode-insert',sharedReceipt:'ordnode-size',host,cases,description:'Actual native finite cached-size balanced ordered binary tree records. First-order PA node size graph transport, positivity/zero, balance ratio delta=3 and monotonicity, left/right/double rotation size laws, verified structural symmetry and native recursive tree size.'})
