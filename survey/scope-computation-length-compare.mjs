import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeComputationLength']
const host=('import Mathlib.Data.Seq.Computation\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Computation Peanlib.ComputationLength\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Computation."+name;return ['comp_length_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('mem_unique',null,`intro α s a b ha hb
exact memUniquePA ${R} s ha hb`),
c('get_mem',`∀ {α:Type u} (s:Computation α) [h:Terminates s], getCF ${R} s h∈s`,`intro α s h
exact getMemPA ${R} s h`),
c('get_eq_of_mem',`∀ {α:Type u} (s:Computation α) [h:Terminates s] {a:α},a∈s→getCF ${R} s h=a`,`intro α s h a ha
exact getEqPA ${R} s h ha`),
c('get_pure',`∀ {α:Type u} (a:α),getCF ${R} (Computation.pure a) (pureTermCF a)=a`,`intro α a
exact getPurePA ${R} a`),
c('length_pure',`∀ {α:Type u} (a:α),lengthCF (Computation.pure a) (pureTermCF a)=0`,`intro α a
exact lengthPurePA ${R} a`),
c('length_think',`∀ {α:Type u} (s:Computation α) [h:Terminates s],lengthCF (think s) (thinkTermCF s h)=lengthCF s h+1`,`intro α s h
exact lengthThinkPA ${R} s h`),
c('get_think',`∀ {α:Type u} (s:Computation α) [h:Terminates s],getCF ${R} (think s) (thinkTermCF s h)=getCF ${R} s h`,`intro α s h
exact getThinkPA ${R} s h`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'computation-length',sharedReceipt:'seq-length',host,cases,description:'Native Computation finite least successful marker time and eventual output uniqueness via actual first-order PA bounded beta-table search and stable witness transport.'})
