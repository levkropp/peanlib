import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeComputationLength','ScopeComputationResults','ScopeComputationBindCore','ScopeComputationBindResults']
const host=('import Mathlib.Data.Seq.Computation\nimport Replay\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u v\nopen Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.ComputationBindResults\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Computation."+name;return ['comp_bind_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('results_bind',`∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β} {m n:Nat},resultsCF s a m→resultsCF (f a) b n→resultsCF (bindCF s f) b (n+m)`,`intro α β s f a b m n h1 h2
exact resultBindPA ${R} h1 h2`),
c('of_results_bind',`∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {b:β} {k:Nat},resultsCF (bindCF s f) b k→∃ a m n,resultsCF s a m∧resultsCF (f a) b n∧k=n+m`,`intro α β s f b k h
exact ofResultBindPA ${R} h`),
c('mem_bind',`∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β},a∈s→b∈f a→b∈bindCF s f`,`intro α β s f a b ha hb
exact memBindPA ${R} ha hb`),
c('exists_of_mem_bind',`∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {b:β},b∈bindCF s f→∃ a∈s,b∈f a`,`intro α β s f b h
exact memOfBindPA ${R} h`),
c('get_bind',`∀ {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) [hs:Terminates s] [hf:Terminates (f (getCF ${R} s hs))],getCF ${R} (bindCF s f) (bindTermPA ${R} s f hs hf)=getCF ${R} (f (getCF ${R} s hs)) hf`,`intro α β s f hs hf
exact getBindPA ${R} s f hs hf`),
c('length_bind',`∀ {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) [hs:Terminates s] [hf:Terminates (f (getCF ${R} s hs))],lengthCF (bindCF s f) (bindTermPA ${R} s f hs hf)=lengthCF (f (getCF ${R} s hs)) hf+lengthCF s hs`,`intro α β s f hs hf
exact lengthBindPA ${R} s f hs hf`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'computation-bind',sharedReceipt:'seq-length',host,cases,description:'Finite native Computation bind composition via actual PA least marker proof and finite-state trace, clean whole native bind/corec definition with exact kernel comparison, forward and backward finite result time and witness composition.'})
