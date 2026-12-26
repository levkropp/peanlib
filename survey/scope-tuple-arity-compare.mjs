import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Fin.Tuple.Curry\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem rotGetMem')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeTupleCurry.lean.inc')+'\n'+read('survey/ScopeTupleArity.lean.inc')+'\nuniverse u\nopen Peanlib.TupleCurry Peanlib.FinTupleCons\n'
const c=(source,type,proof)=>['tuple_curry_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Function.fromTypes_zero',`∀ (p:Fin 0→Type u) (τ:Type u),arityCF ${R} p τ=τ`,`intro p τ
exact arityZeroPA ${R} p τ`),
c('Function.fromTypes_nil',`∀ (τ:Type u),arityCF ${R} emptyTypesCF τ=τ`,`intro τ
exact arityNilPA ${R} τ`),
c('Function.fromTypes_succ',`∀ {n:Nat} (p:Fin (n+1)→Type u) (τ:Type u),arityCF ${R} p τ=(headCode ${R} p→arityCF ${R} (tailCode ${R} p) τ)`,`intro n p τ
exact aritySuccPA ${R} p τ`),
c('Function.fromTypes_cons',`∀ {n:Nat} (A:Type u) (p:Fin n→Type u) (τ:Type u),arityCF ${R} (consCF (α:=fun _=>Type u) A p) τ=(A→arityCF ${R} p τ)`,`intro n A p τ
exact arityConsPA ${R} A p τ`),
c('Function.FromTypes.const_zero',`∀ (p:Fin 0→Type u) {τ:Type u} (t:τ),constCF ${R} p t=t`,`intro p τ t
exact constZeroPA ${R} p t`),
c('Function.FromTypes.const_succ',`∀ {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ),constCF ${R} p t=(fun _=>constCF ${R} (tailCode ${R} p) t)`,`intro n p τ t
exact constSuccPA ${R} p t`),
c('Function.FromTypes.const_succ_apply',`∀ {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ) (x:p (headIdxPA ${R} n)),constCF ${R} p t x=constCF ${R} (tailCode ${R} p) t`,`intro n p τ t x
exact constSuccApplyPA ${R} p t x`),
c('Function.ofArity_zero',`∀ (A B:Type u),homCF ${R} A B 0=B`,`intro A B
exact homZeroPA ${R} A B`),
c('Function.ofArity_succ',`∀ (A B:Type u) (n:Nat),homCF ${R} A B n.succ=(A→homCF ${R} A B n)`,`intro A B n
exact homSuccPA ${R} A B n`),
c('Function.OfArity.const_zero',`∀ (A:Type u) {B:Type u} (b:B),homConstCF ${R} A b 0=b`,`intro A B b
exact homConstZeroPA ${R} A b`),
c('Function.OfArity.const_succ',`∀ (A:Type u) {B:Type u} (b:B) (n:Nat),homConstCF ${R} A b n.succ=(fun _=>homConstCF ${R} A b n)`,`intro A B b n
exact homConstSuccPA ${R} A b n`),
c('Function.OfArity.const_succ_apply',`∀ (A:Type u) {B:Type u} (b:B) (n:Nat) (x:A),homConstCF ${R} A b n.succ x=homConstCF ${R} A b n`,`intro A B b n x
exact homConstSuccApplyPA ${R} A b n x`),
c('Function.FromTypes.fromTypes_fin_const',`∀ (A B:Type u) (n:Nat),arityCF ${R} (fun (_:Fin n)=>A) B=homCF ${R} A B n`,`intro A B n
exact homTypePA ${R} A B n`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'tuple-arity',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual original finite heterogeneous and homogeneous arity type/constant recursions, checked PA zero and successor index witnesses drive exact native Nat.brecOn type-former and value-function computations. Full universe polymorphism/type family and arbitrary result carriers retained; equality of whole native functions/types by judgmental recursion, no extensionality.'})
