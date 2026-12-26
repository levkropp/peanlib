import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Fin.Tuple.Curry\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem rotGetMem')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeTupleCurry.lean.inc')+'\nuniverse u\nopen Peanlib.TupleCurry Peanlib.FinTupleCons\n'
const c=(source,type,proof)=>['tuple_curry_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {n:Nat} {A:Type u} {p:Fin n→Type u} {τ:Type u}'
const S='∀ {n:Nat} {p:Fin (n+1)→Type u} {τ:Type u}'
const B='∀ {p:Fin 2→Type u} {τ:Type u}'
const cases=[
c('Function.FromTypes.uncurry_apply_cons',T+` (f:arityCF ${R} (consCF (α:=fun _=>Type u) A p) τ) (a:A) (args:∀ i,p i),uncurryCF ${R} f (consCF a args)=uncurryCF ${R} (p:=p) (f a) args`,`intro n A p τ f a args
exact uncConsPA ${R} f a args`),
c('Function.FromTypes.uncurry_apply_succ',S+` (f:arityCF ${R} p τ) (args:∀ i,p i),uncurryCF ${R} f args=uncurryCF ${R} (p:=tailCode ${R} p) (f (headCode ${R} args)) (tailCode ${R} args)`,`intro n p τ f args
exact uncSuccPA ${R} f args`),
c('Function.FromTypes.curry_apply_cons',T+` (f:(∀ i,consCF (α:=fun _=>Type u) A p i)→τ) (a:A),curryCF ${R} f a=curryCF ${R} (p:=p) (fun args=>f (consCF a args))`,`intro n A p τ f a
exact curryConsPA ${R} f a`),
c('Function.FromTypes.curry_apply_succ',S+` (f:(∀ i,p i)→τ) (a:p (headIdxPA ${R} n)),curryCF ${R} f a=curryCF ${R} (p:=tailCode ${R} p) (fun args=>f (consCF a args))`,`intro n p τ f a
exact currySuccPA ${R} f a`),
c('Function.FromTypes.curry_two_eq_curry',B+` (f:(∀ i,p i)→τ),curryCF ${R} f=Function.curry (f ∘ unpackTwoCF ${R} p)`,`intro p τ f
exact curryTwoPA ${R} f`),
c('Function.FromTypes.uncurry_two_eq_uncurry',`∀ (p:Fin 2→Type u) (τ:Type u) (f:arityCF ${R} p τ),uncurryCF ${R} f=Function.uncurry f ∘ packTwoCF ${R} p`,`intro p τ f
exact uncurryTwoPA ${R} p τ f`),
c('Function.OfArity.curry_two_eq_curry',`∀ {A B:Type u} (f:(Fin 2→A)→B),curryCF ${R} (p:=fun _=>A) f=Function.curry (f ∘ unpackTwoCF ${R} (fun _=>A))`,`intro A B f
exact curryTwoPA ${R} (p:=fun _=>A) f`),
c('Function.OfArity.uncurry_two_eq_uncurry',`∀ {A B:Type u} (f:arityCF ${R} (n:=2) (fun _=>A) B),uncurryCF ${R} f=Function.uncurry f ∘ packTwoCF ${R} (fun _=>A)`,`intro A B f
exact uncurryTwoPA ${R} (fun _=>A) B f`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'tuple-curry',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual full native finite heterogeneous/homogeneous currying arity constructor, successor and two-coordinate computation laws. Choice-free native recursive FromTypes type/function clones with checked PA bounded head/successor index reads and dependent tuple constructor correspondence. Whole original universes, argument families and supplied functions retained, no extensional inverse equality.'})
