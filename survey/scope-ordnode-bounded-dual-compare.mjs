import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendAssocPA')[1].split('end Peanlib.ScopeListSum')[0]
const boundHost=read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+read('survey/ScopeBinaryEncodingParity.lean.inc').split('namespace Peanlib.BitView')[0]+'\n'+read('survey/ScopeOrdnodeBoundedClean.lean.inc')+'\n'+read('survey/ScopeOrdnodeBoundedList.lean.inc')+'\n'+read('survey/ScopeOrdnodeBoundedHost.lean.inc')+'\n'+read('survey/ScopeOrdnodeBoundedDual.lean.inc')
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Mathlib.Data.Nat.Bits\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendAssocPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\n'+boundHost+'\nuniverse u\nopen Peanlib.OrdnodeTraverse Peanlib.OrdnodeBounded\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,proof)=>['ordnode_bounded_dual_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.Bounded.dual',`∀ {α:Type u} [Preorder α] {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → @boundedCF αᵒᵈ (OrderDual.instPreorder α) (Ordnode.dual t) hi lo`,`intro α inst t lo hi h
exact boundedDualPA ${R} t lo hi h`),
c('Ordnode.Bounded.dual_iff',`∀ {α:Type u} [Preorder α] {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi ↔ @boundedCF αᵒᵈ (OrderDual.instPreorder α) (Ordnode.dual t) hi lo`,`intro α inst t lo hi
exact boundedDualIffPA ${R} t lo hi`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-bounded-dual',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native bounded preorder binary tree via exact kernel-defeq clean sparse Option matcher, PA indexed inorder traversal, endpoint chain relations, monotonicity, finite membership separation and constructive order-bound transfer.'})
