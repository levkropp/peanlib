import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodePA\n'
const c=(source,proof)=>['ordnode_size_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.not_le_delta',`intro s h g
exact notZero ${R} s h g`),
c('Ordnode.delta_lt_false',`intro a b h g
exact deltaBad ${R} a b h g`),
c('Ordnode.BalancedSz.symm',`intro l r h
exact balancedSymPA ${R} h`),
c('Ordnode.balancedSz_zero',`intro l
exact balancedZeroPA ${R} l`),
c('Ordnode.balancedSz_up',`intro l r₁ r₂ h₁ h₂ h
exact balancedUpPA ${R} h₁ h₂ h`),
c('Ordnode.balancedSz_down',`intro l r₁ r₂ h₁ h₂ h
exact balancedDownPA ${R} h₁ h₂ h`),
c("Ordnode.Sized.node'",`intro α l x r hl hr
exact makeSizedPA ${R} hl hr`),
c('Ordnode.size_eq_realSize',`intro α t h
exact sizeRealPA ${R} t h`),
c('Ordnode.Sized.pos',`intro α s l x r h
exact sizedPosPA ${R} h`),
c('Ordnode.Sized.size_eq_zero',`intro α t h
exact sizeZeroPA ${R} t h`),
c('Ordnode.Sized.dual',`intro α t h
exact sizedDualPA ${R} t h`),
c('Ordnode.Sized.dual_iff',`intro α t
exact sizedDualIffPA ${R} t`),
c('Ordnode.Balanced.dual',`intro α t h
exact balancedDualPA ${R} t h`),
c("Ordnode.dual_node'",`intro α l x r
exact dualNodePA ${R} l x r`),
c('Ordnode.dual_node3L',`intro α l x m y r
exact dualNode3LPA ${R} l x m y r`),
c('Ordnode.dual_node3R',`intro α l x m y r
exact dualNode3RPA ${R} l x m y r`),
c('Ordnode.dual_node4L',`intro α l x m y r
exact dualNode4LPA ${R} l x m y r`),
c('Ordnode.dual_node4R',`intro α l x m y r
exact dualNode4RPA ${R} l x m y r`),
c('Ordnode.node3L_size',`intro α l x m y r
exact node3LSizePA ${R}`),
c('Ordnode.node3R_size',`intro α l x m y r
exact node3RSizePA ${R}`),
c('Ordnode.node4L_size',`intro α l x m y r hm
exact node4LSizePA ${R} hm`)
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_size_82c453a5c87afa54',cohort:'ordnode-size',host,cases,description:'Actual native finite cached-size balanced ordered binary tree records. First-order PA node size graph transport, positivity/zero, balance ratio delta=3 and monotonicity, left/right/double rotation size laws, verified structural symmetry and native recursive tree size.'})
