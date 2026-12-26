import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeAckermannClean','ScopeAckermannGraph','ScopeAckermannBounds']
const host=('import Mathlib.Computability.Ackermann\nimport Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeAckermannGraph'?x.replace('abbrev Cert := type_of% Replay.exportedNegative',read('survey/ScopeAckermannTotalType.lean.inc').trim()):x}).join('\n')+'\nopen Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannBounds\n').replaceAll('→',' → ')
const c=(source,type,proof)=>['ack_bound_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('ack_one',`∀ n:Nat,ackCF 1 n=n+2`,`intro n
exact onePA ${R} n`),
c('ack_two',`∀ n:Nat,ackCF 2 n=2*n+3`,`intro n
exact twoPA ${R} n`),
c('ack_pos',`∀ m n:Nat,0<ackCF m n`,`intro m n
exact posPA ${R} m n`),
c('one_lt_ack_succ_left',`∀ m n:Nat,1<ackCF (m+1) n`,`intro m n
exact oneLtLeftPA ${R} m n`),
c('one_lt_ack_succ_right',`∀ m n:Nat,1<ackCF m (n+1)`,`intro m n
exact oneLtRightPA ${R} m n`),
c('ack_strictMono_right',`∀ m:Nat,StrictMono (ackCF m)`,`intro m
exact strictRightPA ${R} m`),
c('ack_mono_right',`∀ m:Nat,Monotone (ackCF m)`,`intro m
exact monoCF (strictRightPA ${R} m)`),
c('ack_injective_right',`∀ m:Nat,Function.Injective (ackCF m)`,`intro m
exact injCF (strictRightPA ${R} m)`),
c('ack_lt_iff_right',`∀ {m i j:Nat},ackCF m i<ackCF m j↔i<j`,`intro m i j
exact ltIffCF (strictRightPA ${R} m) i j`),
c('ack_le_iff_right',`∀ {m i j:Nat},ackCF m i≤ackCF m j↔i≤j`,`intro m i j
exact leIffCF (strictRightPA ${R} m) i j`),
c('ack_inj_right',`∀ {m i j:Nat},ackCF m i=ackCF m j↔i=j`,`intro m i j
exact eqIffCF (strictRightPA ${R} m) i j`),
c('max_ack_right',`∀ m i j:Nat,ackCF m (max i j)=max (ackCF m i) (ackCF m j)`,`intro m i j
exact maxCF (strictRightPA ${R} m) i j`),
c('add_lt_ack',`∀ m n:Nat,m+n<ackCF m n`,`intro m n
exact lowerPA ${R} m n`),
c('add_add_one_le_ack',`∀ m n:Nat,m+n+1≤ackCF m n`,`intro m n
exact lowerPA ${R} m n`),
c('lt_ack_left',`∀ m n:Nat,m<ackCF m n`,`intro m n
exact Nat.lt_of_le_of_lt (Nat.le_add_right m n) (lowerPA ${R} m n)`),
c('lt_ack_right',`∀ m n:Nat,n<ackCF m n`,`intro m n
exact Nat.lt_of_le_of_lt (Nat.le_add_left n m) (lowerPA ${R} m n)`),
c('ack_strictMono_left',`∀ n:Nat,StrictMono (fun m=>ackCF m n)`,`intro n
exact strictLeftPA ${R} n`),
c('ack_mono_left',`∀ n:Nat,Monotone (fun m=>ackCF m n)`,`intro n
exact monoCF (strictLeftPA ${R} n)`),
c('ack_injective_left',`∀ n:Nat,Function.Injective (fun m=>ackCF m n)`,`intro n
exact injCF (strictLeftPA ${R} n)`),
c('ack_lt_iff_left',`∀ {i j n:Nat},ackCF i n<ackCF j n↔i<j`,`intro i j n
exact ltIffCF (strictLeftPA ${R} n) i j`),
c('ack_le_iff_left',`∀ {i j n:Nat},ackCF i n≤ackCF j n↔i≤j`,`intro i j n
exact leIffCF (strictLeftPA ${R} n) i j`),
c('ack_inj_left',`∀ {i j n:Nat},ackCF i n=ackCF j n↔i=j`,`intro i j n
exact eqIffCF (strictLeftPA ${R} n) i j`),
c('max_ack_left',`∀ i j n:Nat,ackCF (max i j) n=max (ackCF i n) (ackCF j n)`,`intro i j n
exact maxCF (strictLeftPA ${R} n) i j`),
c('ack_le_ack',`∀ {m p n k:Nat},m≤p→n≤k→ackCF m n≤ackCF p k`,`intro m p n k hm hn
exact monoBothPA ${R} hm hn`),
c('ack_succ_right_le_ack_succ_left',`∀ m n:Nat,ackCF m (n+1)≤ackCF (m+1) n`,`intro m n
exact rightSuccLeLeftSuccPA ${R} m n`)
]
const taskId=process.env.ACK_COMBINED_TASK_ID
await groupedCohort({stage:process.argv[2],taskId,cohort:'ackermann-bounds',host,cases,description:'Pure PA Ackermann finite graph totality/functionality compound with full nested PA induction lower bound, strict monotonicity in each argument, and actual rank1/rank2 closed values; native whole ack function exact clean bridge and individual fresh source checks.'})
