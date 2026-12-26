import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeAckermannClean','ScopeAckermannGraph','ScopeAckermannPairGrowth']
const host=('import Mathlib.Computability.Ackermann\nimport Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeAckermannGraph'?x.replace('abbrev Cert := type_of% Replay.exportedNegative',read('survey/ScopeAckermannTotalType.lean.inc').trim()):x}).join('\n')+'\nopen Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannPairGrowth\n').replaceAll('→',' → ')
const c=(source,type,proof)=>['ack_pair_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('ack_pair_lt',`∀ m n k:Nat,ackCF m (pairCF n k)<ackCF (m+4) (max n k)`,`intro m n k
exact growthPA ${R} m n k`)
]
await groupedCohort({stage:process.argv[2],taskId:process.env.ACK_PAIR_TASK_ID,cohort:'ackermann-pair',host,cases,description:'Actual pure PA finite Ackermann graph growth under native natural pairing, complete pairing polynomial bound and rank-four comparison from checked graph recursion. Full normalized source matching and independent stock fresh audit.'})
