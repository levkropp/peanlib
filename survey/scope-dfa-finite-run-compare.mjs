import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix','ScopeListBasicFold','ScopeDFAFiniteRun']
const host=('import Mathlib.Computability.DFA\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeListBasicFold'?x.split('theorem basicReverseFoldlPA')[0]+'end Peanlib.ScopeListSum\n':x}).join('\n')+"\nuniverse u v w z\nopen DFA Peanlib.DFAFiniteRun\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="DFA."+name;return ['dfa_run_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('evalFrom_append_singleton',null,`intro α σ M s x a
exact evalConcatPA ${R} M s x a`),
c('eval_append_singleton',null,`intro α σ M x a
exact evalConcatPA ${R} M M.start x a`),
c('evalFrom_of_append',null,`intro α σ M s x y
exact evalAppendPA ${R} M s x y`),
c('evalFrom_of_pow',null,`intro α σ M x y s hx hy
exact evalStarPA ${R} M hx hy`),
c('evalFrom_comap',null,`intro α σ M β f s x
exact evalComapPA ${R} M f s x`),
c('eval_comap',null,`intro α σ M β f x
exact evalComapPA ${R} M f M.start x`),
c('evalFrom_reindex',`∀ {α:Type u} {σ:Type v} (M:DFA α σ) {τ:Type z} (g:σ≃τ) (s:τ) (x:List α),(reindexCF g M).evalFrom s x=g.toFun (M.evalFrom (g.invFun s) x)`,`intro α σ M τ g s x
exact evalReindexPA ${R} M g s x`),
c('eval_reindex',`∀ {α:Type u} {σ:Type v} (M:DFA α σ) {τ:Type z} (g:σ≃τ) (x:List α),(reindexCF g M).eval x=g.toFun (M.eval x)`,`intro α σ M τ g x
exact evalReindexStartPA ${R} M g x`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'dfa-finite-run',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual DFA finite input word trajectories, state fold composition and relabeling via checked PA finite prefix index steps. Language star loop evaluated from an explicit finite list of factors, no extensional language set equality.'})
