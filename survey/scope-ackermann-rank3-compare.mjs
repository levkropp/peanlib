import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeAckermannClean','ScopeAckermannGraph','ScopeFinEnumFinTableBase','ScopeAckermannRank3']
const host=('import Mathlib.Computability.Ackermann\nimport Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeAckermannGraph'?x.replace('abbrev Cert := type_of% Replay.exportedNegative',read('survey/ScopeAckermannTotalType.lean.inc').trim()):x}).join('\n')+'\nopen Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannRank3\n').replaceAll('→',' → ')
const c=(source,type,proof)=>['ack_rank3_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('ack_three',`∀ n:Nat,ackCF 3 n=Nat.pow 2 (n+3)-3`,`intro n
exact rankThreePA ${R} n`)
]
await groupedCohort({stage:process.argv[2],taskId:process.env.ACK_RANK3_TASK_ID,cohort:'ackermann-rank3',host,cases,description:'Actual native ack rank 3 closed exponential formula; pure PA graph induction using rank-two identity and certified power recurrence, totality and function graph realization.'})
