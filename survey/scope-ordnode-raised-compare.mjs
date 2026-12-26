import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeRaised']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u\nopen Peanlib.OrdnodeRaised\n'
const c=(source,proof)=>['ordnode_raised_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.raised_iff',`intro n m
exact raisedIffPA ${R} n m`),
c('Ordnode.Raised.dist_le',`intro n m h
exact raisedDistPA ${R} h`),
c("Ordnode.Raised.dist_le'",`intro n m h
exact raisedDistRevPA ${R} h`),
c('Ordnode.Raised.add_left',`intro k n m h
exact raiseLeftPA ${R} k h`),
c('Ordnode.Raised.add_right',`intro k n m h
exact raiseRightPA ${R} k h`),
c('Ordnode.Raised.right',`intro α l x₁ x₂ r₁ r₂ h
exact raiseNodePA ${R} h`)
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_raised_62c96814a93279cb',cohort:'ordnode-raised',host,cases,description:'Actual native Ordnode one-step size growth, PA linear successor/translation laws and first-order distance graph, preserving cached-node growth.'})
