import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendAssocPA')[1].split('end Peanlib.ScopeListSum')[0]
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendAssocPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\nuniverse u\nopen Peanlib.OrdnodeTraverse\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,proof)=>['ordnode_traverse_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.foldr_cons_eq_toList',`intro α t r
exact foldrTraversePA ${R} t r`),
c('Ordnode.toList_node',`intro α s l x r
exact toListNodePA ${R} s l x r`),
c('Ordnode.emem_iff_mem_toList',`intro α a t
exact ememTraversePA ${R} a t`),
c('Ordnode.all_iff_forall',`intro α p t
exact allEmemPA ${R} p t`),
c('Ordnode.any_iff_exists',`intro α p t
exact anyEmemPA ${R} p t`),
c('Ordnode.emem_iff_all',`intro α a t
exact ememAllPA ${R} a t`),
c("Ordnode.length_toList'",`intro α t
exact lengthRealPA ${R} t`),
c('Ordnode.length_toList',`intro α t h
exact lengthSizedPA ${R} t h`),
c('Ordnode.equiv_iff',`intro α l r hl hr
exact equivListPA ${R} l r hl hr`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-traverse',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native ordered binary-tree inorder fold and finite list traversal, checked PA index partition, append associativity, element membership, universal/existential coverage, actual cached-size tally and equivalence.'})
