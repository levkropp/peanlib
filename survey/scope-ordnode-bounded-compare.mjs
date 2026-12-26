import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendAssocPA')[1].split('end Peanlib.ScopeListSum')[0]
const boundHost=read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+read('survey/ScopeBinaryEncodingParity.lean.inc').split('namespace Peanlib.BitView')[0]+'\n'+read('survey/ScopeOrdnodeBoundedClean.lean.inc')+'\n'+read('survey/ScopeOrdnodeBoundedList.lean.inc')+'\n'+read('survey/ScopeOrdnodeBoundedHost.lean.inc')
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Mathlib.Data.Nat.Bits\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendAssocPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\n'+boundHost+'\nuniverse u\nopen Peanlib.OrdnodeTraverse Peanlib.OrdnodeBounded\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,proof)=>['ordnode_bounded_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.Bounded.weak_left',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t none hi`,`intro α inst t lo hi h
exact weakLeftPA ${R} t lo hi h`),
c('Ordnode.Bounded.weak_right',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t lo none`,`intro α inst t lo hi h
exact weakRightPA ${R} t lo hi h`),
c('Ordnode.Bounded.weak',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t none none`,`intro α inst t lo hi h
exact weakBothPA ${R} t lo hi h`),
c('Ordnode.Bounded.mono_left',`∀ {α:Type u} [Preorder α],∀ {x y:α},x≤y → ∀ {t:Ordnode α} {hi:Option α},boundedCF t (some y) hi → boundedCF t (some x) hi`,`intro α inst x y e t hi h
exact monoLeftPA ${R} t hi e h`),
c('Ordnode.Bounded.mono_right',`∀ {α:Type u} [Preorder α],∀ {x y:α},x≤y → ∀ {t:Ordnode α} {lo:Option α},boundedCF t lo (some x) → boundedCF t lo (some y)`,`intro α inst x y e t lo h
exact monoRightPA ${R} t lo e h`),
c('Ordnode.Bounded.to_lt',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {x y:α},boundedCF t (some x) (some y) → x<y`,`intro α inst t x y h
exact boundedLtPA ${R} t x y h`),
c('Ordnode.Bounded.to_nil',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) lo hi`,`intro α inst t lo hi h
exact boundedNilPA ${R} t lo hi h`),
c('Ordnode.Bounded.trans_left',`∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {x:α} {lo hi:Option α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → boundedCF t₂ lo hi`,`intro α inst t₁ t₂ x lo hi h g
exact boundedTransLeftPA ${R} t₁ t₂ lo hi x h g`),
c('Ordnode.Bounded.trans_right',`∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {x:α} {lo hi:Option α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → boundedCF t₁ lo hi`,`intro α inst t₁ t₂ x lo hi h g
exact boundedTransRightPA ${R} t₁ t₂ lo hi x h g`),
c('Ordnode.Bounded.mem_lt',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo:Option α} {x:α},boundedCF t lo (some x) → t.All (fun a=>a<x)`,`intro α inst t lo x h
exact boundedMemLtPA ${R} t lo x h`),
c('Ordnode.Bounded.mem_gt',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {hi:Option α} {x:α},boundedCF t (some x) hi → t.All (fun a=>x<a)`,`intro α inst t hi x h
exact boundedMemGtPA ${R} t hi x h`),
c('Ordnode.Bounded.of_lt',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α} {x:α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) lo (some x) → t.All (fun a=>a<x) → boundedCF t lo (some x)`,`intro α inst t lo hi x h g a
exact boundedOfLtPA ${R} t lo hi x h g a`),
c('Ordnode.Bounded.of_gt',`∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α} {x:α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) (some x) hi → t.All (fun a=>x<a) → boundedCF t (some x) hi`,`intro α inst t lo hi x h g a
exact boundedOfGtPA ${R} t lo hi x h g a`),
c('Ordnode.Bounded.to_sep',`∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {lo hi:Option α} {x:α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → t₁.All (fun a=>t₂.All (fun b=>a<b))`,`intro α inst t₁ t₂ lo hi x h g
exact boundedSeparatePA ${R} t₁ t₂ lo hi x h g`),
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-bounded',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native bounded preorder binary tree via exact kernel-defeq clean sparse Option matcher, PA indexed inorder traversal, endpoint chain relations, monotonicity, finite membership separation and constructive order-bound transfer.'})
