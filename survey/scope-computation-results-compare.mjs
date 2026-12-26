import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeComputationLength','ScopeComputationResults']
const host=('import Mathlib.Data.Seq.Computation\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Computation Peanlib.ComputationLength Peanlib.ComputationResults\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Computation."+name;return ['comp_results_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('results_of_terminates',`∀ {α:Type u} (s:Computation α) [h:Terminates s],resultsCF s (getCF ${R} s h) (lengthCF s h)`,`intro α s h
exact resultGetPA ${R} s h`),
c('results_pure',`∀ {α:Type u} (a:α),resultsCF (Computation.pure a) a 0`,`intro α a
exact resultPurePA ${R} a`),
c('Results.val_unique',`∀ {α:Type u} {s:Computation α} {a b:α} {m n:Nat},resultsCF s a m→resultsCF s b n→a=b`,`intro α s a b m n ha hb
exact resultValUniquePA ${R} ha hb`),
c('results_think',`∀ {α:Type u} {s:Computation α} {a:α} {n:Nat},resultsCF s a n→resultsCF (think s) a (n+1)`,`intro α s a n h
exact resultThinkPA ${R} h`),
c('of_results_think',`∀ {α:Type u} {s:Computation α} {a:α} {n:Nat},resultsCF (think s) a n→∃ m,resultsCF s a m∧n=m+1`,`intro α s a n h
exact ofResultThinkPA ${R} h`),
c('results_think_iff',`∀ {α:Type u} {s:Computation α} {a:α} {n:Nat},resultsCF (think s) a (n+1)↔resultsCF s a n`,`intro α s a n
exact resultThinkIffPA ${R}`),
c('results_thinkN',`∀ {α:Type u} {s:Computation α} {a:α} {m:Nat} (n:Nat),resultsCF s a m→resultsCF (thinkN s n) a (m+n)`,`intro α s a m n h
exact resultThinkNPA ${R} n h`),
c('results_thinkN_pure',`∀ {α:Type u} (a:α) (n:Nat),resultsCF (thinkN (Computation.pure a) n) a n`,`intro α a n
exact resultThinkNPurePA ${R} a n`),
c('length_thinkN',`∀ {α:Type u} (s:Computation α) [h:Terminates s] (n:Nat),lengthCF (thinkN s n) (thinkNTermCF s h n)=lengthCF s h+n`,`intro α s h n
exact lengthThinkNPA ${R} s h n`),
c('get_thinkN',`∀ {α:Type u} (s:Computation α) [h:Terminates s] (n:Nat),getCF ${R} (thinkN s n) (thinkNTermCF s h n)=getCF ${R} s h`,`intro α s h n
exact getThinkNPA ${R} s h n`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'computation-results',sharedReceipt:'seq-length',host,cases,description:'Actual Computation finite successful-state delay and Results arithmetic, with PA least marker witness and trace-based result uniqueness, native length and results definitionally equal.'})
