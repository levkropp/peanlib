import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeRotateHost']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodePA\n'
const c=(source,proof)=>['ordnode_rotate_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.Sized.node3L',`intro α l x m y r hl hm hr
exact sizedNode3LPA ${R} hl hm hr`),
c('Ordnode.Sized.node3R',`intro α l x m y r hl hm hr
exact sizedNode3RPA ${R} hl hm hr`),
c('Ordnode.Sized.node4L',`intro α l x m y r hl hm hr
exact sizedNode4LPA ${R} hl hm hr`),
c('Ordnode.dual_rotateL',`intro α l x r
exact dualRotateLPA ${R} l x r`),
c('Ordnode.dual_rotateR',`intro α l x r
exact dualRotateRPA ${R} l x r`),
c('Ordnode.Sized.rotateL',`intro α l x r hl hr
exact sizedRotateLPA ${R} hl hr`),
c('Ordnode.Sized.rotateR',`intro α l x r hl hr
exact sizedRotateRPA ${R} hl hr`),
c('Ordnode.Sized.rotateL_size',`intro α l x r hr
exact rotateLSizePA ${R} hr`),
c('Ordnode.Sized.rotateR_size',`intro α l x r hl
exact rotateRSizePA ${R} hl`),
c("Ordnode.dual_balance'",`intro α l x r
exact dualBalancePA ${R} l x r`),
c("Ordnode.Sized.balance'",`intro α l x r hl hr
exact sizedBalancePA ${R} hl hr`),
c("Ordnode.size_balance'",`intro α l x r hl hr
exact sizeBalancePA ${R} hl hr`)
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_size_82c453a5c87afa54',cohort:'ordnode-rotate',sharedReceipt:'ordnode-size',host,cases,description:'Actual native finite cached-size balanced ordered binary tree records. First-order PA node size graph transport, positivity/zero, balance ratio delta=3 and monotonicity, left/right/double rotation size laws, verified structural symmetry and native recursive tree size.'})
