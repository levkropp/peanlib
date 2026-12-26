import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host=('import Mathlib.Data.Fin.Fin2\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeFin2Exact.lean.inc')+'\nuniverse u\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,intro,proof)=>['fin2_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : F2Cert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('Fin2.IsLT.zero','∀ n:Nat,Fin2.IsLT 0 (n+1)','n','exact ⟨f2Zero cert n⟩'),
c('Fin2.IsLT.succ','∀ (m n:Nat) [_l:Fin2.IsLT m n],Fin2.IsLT (m+1) (n+1)','m n l','exact ⟨f2Shift cert l.h⟩'),
c('Fin2.rev_last','∀ {n:Nat},(@Fin2.last n).rev=Fin2.fz','n','exact f2RevLastPA cert n'),
c('Fin2.rev_castSucc','∀ {n:Nat} (i:Fin2 n),i.castSucc.rev=Fin2.fs i.rev','n i','exact f2RevCastPA cert i'),
c('Fin2.rev_rev','∀ {n:Nat} (i:Fin2 n),i.rev.rev=i','n i','exact f2RevRevPA cert i'),
c('Fin2.rev_involutive','∀ {n:Nat},Function.Involutive (@Fin2.rev n)','n i','exact f2RevRevPA cert i'),
c('Fin2.toFin_fs','∀ {n:Nat} (i:Fin2 n),f2ToCF (Fin2.fs i)=f2SuccCF (f2ToCF i)','n i','exact f2ToFS cert i'),
c('Fin2.ofFin_zero','∀ n:Nat,f2OfCF (f2ZeroCF n)=(@Fin2.fz n)','n','exact f2OfZero cert n'),
c('Fin2.ofFin_succ','∀ {n:Nat} (i:Fin n),f2OfCF (f2SuccCF i)=Fin2.fs (f2OfCF i)','n i','exact f2OfSucc cert i'),
c('Fin2.toFin_ofFin','∀ {n:Nat} (i:Fin n),f2ToCF (f2OfCF i)=i','n i','exact f2ToOf cert i'),
c('Fin2.ofFin_toFin','∀ {n:Nat} (i:Fin2 n),f2OfCF (f2ToCF i)=i','n i','exact f2OfTo cert i')
]
await groupedCohort({stage:process.argv[2],taskId:'fin2_524c9bdb89f260dd',cohort:'fin2',sharedReceipt:'fin2-core',host,cases,description:'Actual inductive Fin2 and bounded Fin conversions. PA certified successor/predecessor bounds and both complement recurrence directions/uniqueness yield full reversal and native inverse. Kernel-defeq clean native Fin2.brecOn/Nat.brecOn conversion recursors remove incidental proof-extensionality dependencies; original raw type audited separately.'})
