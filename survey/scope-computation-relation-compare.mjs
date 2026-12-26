import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeComputationLength','ScopeComputationResults','ScopeComputationBindCore','ScopeComputationBindResults','ScopeComputationRelation']
const host=('import Mathlib.Data.Seq.Computation\nimport Replay\nset_option linter.unnecessarySeqFocus false\nset_option linter.unusedVariables false\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u v w x\nopen Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.ComputationBindResults Peanlib.ComputationRelation\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Computation."+name;return ['comp_rel_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('mem_promises',null,`intro α s a h
exact promisesPA ${R} h`),
c('get_promises',`∀ {α:Type u} (s:Computation α) [h:Terminates s],Promises s (getCF ${R} s h)`,`intro α s h
exact getPromisesPA ${R} s h`),
c('get_eq_of_promises',`∀ {α:Type u} (s:Computation α) [h:Terminates s] {a:α},Promises s a→getCF ${R} s h=a`,`intro α s h a hp
exact getEqPromisesPA ${R} s h hp`),
c('mem_of_get_eq',`∀ {α:Type u} (s:Computation α) [h:Terminates s] {a:α},getCF ${R} s h=a→a∈s`,`intro α s h a he
exact memOfGetEqPA ${R} s h he`),
c('eq_of_pure_mem',null,`intro α a b h
exact eqPureMemPA ${R} h`),
c('mem_pure_iff',null,`intro α a b
exact memPureIffPA ${R} a b`),
c('equiv_of_mem',null,`intro α s t a hs ht
exact equivOfMemPA ${R} hs ht`),
c('equiv_pure_of_mem',null,`intro α s a h
exact equivPurePA ${R} h`),
c('get_equiv',`∀ {α:Type u} {s t:Computation α} (e:Computation.Equiv s t) [hs:Terminates s] [ht:Terminates t],getCF ${R} s hs=getCF ${R} t ht`,`intro α s t e hs ht
exact getEquivPA ${R} e hs ht`),
c('rel_of_liftRel',null,`intro α β R s t e a b ha hb
exact relOfLiftPA ${R} e ha hb`),
c('liftRel_of_mem',null,`intro α β R a b s t ha hb h
exact liftOfMemPA ${R} ha hb h`),
c('liftRel_pure_left',null,`intro α β R a t
exact liftPureLeftPA ${R} R a t`),
c('liftRel_pure_right',null,`intro α β R s b
exact liftPureRightPA ${R} R s b`),
c('liftRel_pure',null,`intro α β R a b
exact liftPurePA ${R} R a b`),
c('bind_congr',`∀ {α:Type u} {β:Type v} {s t:Computation α} {f g:α→Computation β},Computation.Equiv s t→(∀ a,Computation.Equiv (f a) (g a))→Computation.Equiv (bindCF s f) (bindCF t g)`,`intro α β s t f g h hf
exact bindCongrPA ${R} h hf`),
c('bind_promises',`∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β},Promises s a→Promises (f a) b→Promises (bindCF s f) b`,`intro α β s f a b ha hb
exact bindPromisesPA ${R} ha hb`),
c('liftRel_bind',`∀ {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (R:α→β→Prop) (S:γ→δ→Prop) {s:Computation α} {t:Computation β} {f:α→Computation γ} {g:β→Computation δ},LiftRel R s t→(∀ {a b},R a b→LiftRel S (f a) (g b))→LiftRel S (bindCF s f) (bindCF t g)`,`intro α β γ δ R S s t f g h hfg
exact liftBindPA ${R} R S h hfg`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'computation-relation',sharedReceipt:'seq-length',host,cases,description:'Actual Computation eventual result equality and relational finite-output composition by first-order PA least marker uniqueness and verified native bind finite-state transition witnesses. All source propositions preserved; no arbitrary stream extensionality.'})
