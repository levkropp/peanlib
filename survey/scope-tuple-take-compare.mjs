import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Fin.Tuple.Take\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeTupleTake.lean.inc')+'\nuniverse u\nopen Peanlib.TupleTake\n'
const c=(source,type,proof)=>['tuple_take_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {n:Nat} {A:Fin n→Sort u}'
const S='∀ {n:Nat} {A:Fin (n+1)→Sort u}'
const cases=[
c('Fin.take_apply',T+` (m:Nat) (h:m≤n) (v:∀ i,A i) (i:Fin m),takeCF ${R} m h v i=v (castRef h i)`,`intro n A m h v i
exact takeApplyPA ${R} m h v i`),
c('Fin.take_one',S+` (v:∀ i,A i),takeCF ${R} 1 (Nat.le_add_left 1 n) v=(fun i=>v (castRef (Nat.le_add_left 1 n) i))`,`intro n A v
exact takeOnePA ${R} v`),
c('Fin.take_eq_init',S+` (v:∀ i,A i),takeCF ${R} n (Nat.le_succ n) v=initCF v`,`intro n A v
exact takeInitEqPA ${R} v`),
c('Fin.take_eq_self',T+` (v:∀ i,A i),takeCF ${R} n (Nat.le_refl n) v=v`,`intro n A v
exact takeSelfPA ${R} v`),
c('Fin.take_take',T+` {m k:Nat} (h:m≤k) (g:k≤n) (v:∀ i,A i),takeCF ${R} m h (takeCF ${R} k g v)=takeCF ${R} m (Nat.le_trans h g) v`,`intro n A m k h g v
exact takeTakePA ${R} h g v`),
c('Fin.take_init',S+` (m:Nat) (h:m≤n) (v:∀ i,A i),takeCF ${R} m h (initCF v)=takeCF ${R} m (Nat.le_succ_of_le h) v`,`intro n A m h v
exact takeInitPA ${R} m h v`),
c('Fin.take_repeat',`∀ {n:Nat} {A:Type u} {k:Nat} (m:Nat) (h:m≤n) (a:Fin k→A),takeCF ${R} (m*k) (mulLePA ${R} k h) (repeatCF ${R} n a)=repeatCF ${R} m a`,`intro n A k m h a
exact takeRepeatPA ${R} m h a`),
c('Fin.repeat_apply',`∀ {m k:Nat} {A:Sort u} (a:Fin k→A) (i:Fin (m*k)),repeatCF ${R} m a i=a (modRef i)`,`intro m k A a i
exact repeatApplyPA ${R} a i`)
]
await groupedCohort({stage:process.argv[2],taskId:'tuple_take_b2066d447a2d72f4',cohort:'tuple-take',host,cases,description:'Actual dependent finite tuple take/cast-composition/init/repeat operations. New independently checked PA bounded index inclusion, multiplication bound/positivity and modular remainder graph uniqueness. Clean native index witnesses permit whole original finite functions to be kernel-definitional equal by structure eta and proof irrelevance, not extensionality; no restricted carrier or source specialization.'})
