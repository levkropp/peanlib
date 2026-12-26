import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeAckermannClean','ScopeAckermannGraph','ScopeAckermannAdvanced']
const host=('import Mathlib.Computability.Ackermann\nimport Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeAckermannGraph'?x.replace('abbrev Cert := type_of% Replay.exportedNegative',read('survey/ScopeAckermannTotalType.lean.inc').trim()):x}).join('\n')+'\nopen Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannAdvanced\n').replaceAll('→',' → ')
const c=(source,type,proof)=>['ack_adv_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('ack_ack_lt_ack_max_add_two',`∀ m n k:Nat,ackCF m (ackCF n k)<ackCF (max m n+2) k`,`intro m n k
exact compositionPA ${R} m n k`),
c('ack_add_one_sq_lt_ack_add_three',`∀ m n:Nat,Nat.pow (ackCF m n+1) 2≤ackCF (m+3) n`,`intro m n
exact squareBoundPA ${R} m n`),
c('ack_add_one_sq_lt_ack_add_four',`∀ m n:Nat,ackCF m (Nat.pow (n+1) 2)<ackCF (m+4) n`,`intro m n
exact squareCompositionPA ${R} m n`)
]
await groupedCohort({stage:process.argv[2],taskId:process.env.ACK_ADV_TASK_ID,cohort:'ackermann-advanced',host,cases,description:'Actual pure PA Ackermann finite graph composition and square growth inequalities, nested PA induction and strict argument monotonicity, rank3 power comparison; full native exact source normalization and graph realization.'})
