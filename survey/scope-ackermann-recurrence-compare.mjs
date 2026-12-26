import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeAckermannClean','ScopeAckermannGraph']
const host=('import Mathlib.Computability.Ackermann\nimport Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nopen Peanlib.AckermannClean Peanlib.AckermannGraph\n').replaceAll('→',' → ')
const c=(source,type,proof)=>['ack_rec_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('ack_zero',`∀ n:Nat,ackCF 0 n=n+1`,`intro n
exact ackZeroPA ${R} n`),
c('ack_succ_zero',`∀ m:Nat,ackCF (m+1) 0=ackCF m 1`,`intro m
exact ackSuccZeroPA ${R} m`),
c('ack_succ_succ',`∀ m n:Nat,ackCF (m+1) (n+1)=ackCF m (ackCF (m+1) n)`,`intro m n
exact ackSuccSuccPA ${R} m n`)
]
await groupedCohort({stage:process.argv[2],taskId:'acktotal_d7419738df98cbf7',cohort:'ackermann-recurrence',sharedReceipt:'ackermann-total',host,cases,description:'Pure PA finite beta-coded evaluation DAG Ackermann graph constructors, inversion, nested-induction totality and functionality; whole native well-founded ack definition kernel-defeq to zero-axiom clean function and graph certified via all three recursion equations.'})
