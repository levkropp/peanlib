import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeOptimized','ScopeOrdnodeCache']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodePA\n'
const c=(source,proof)=>['ordnode_optimized_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.dual_balanceL',`intro α l x r
exact dualBalanceLPA ${R} l x r`),
c('Ordnode.dual_balanceR',`intro α l x r
exact dualBalanceRPA ${R} l x r`),
c('Ordnode.size_toOrdNode',`intro α t
exact sizeBinaryTreePA ${R} t`),
c('Ordnode.Sized.size_eq',`intro α s l x r h
exact sizedCachePA ${R} h`),
c("Ordnode.Sized.eq_node'",`intro α s l x r h
exact sizedNodeEqPA ${R} h`),
c('Ordnode.Sized.induction',`intro α t h P base step
exact sizedInductionPA ${R} t h P base step`),
c('Ordnode.pos_size_of_mem',`intro α inst₁ inst₂ x t h hm
exact sizedPositiveMemPA ${R} x t h hm`)
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_size_82c453a5c87afa54',cohort:'ordnode-optimized',sharedReceipt:'ordnode-size',host,cases,description:'Actual native finite cached-size balanced ordered binary tree records. First-order PA node size graph transport, positivity/zero, balance ratio delta=3 and monotonicity, left/right/double rotation size laws, verified structural symmetry and native recursive tree size.'})
