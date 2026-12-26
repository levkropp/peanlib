import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendAssocPA')[1].split('end Peanlib.ScopeListSum')[0]
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendAssocPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\n'+read('survey/ScopeOrdnodeAll.lean.inc')+'\nuniverse u\nopen Peanlib.OrdnodeTraverse\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,proof)=>['ordnode_all_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.All.imp',`intro α p q H t h
exact allImpPA ${R} H t h`),
c('Ordnode.Any.imp',`intro α p q H t h
exact anyImpPA ${R} H t h`),
c('Ordnode.all_singleton',`intro α p x
exact allSingletonPA ${R} p x`),
c('Ordnode.any_singleton',`intro α p x
exact anySingletonPA ${R} p x`),
c('Ordnode.all_dual',`intro α p t
exact allDualTraversePA ${R} p t`),
c('Ordnode.all_node3L',`intro α p l x m y r
exact allNode3LPA ${R} p l x m y r`),
c('Ordnode.all_node3R',`intro α p l x m y r
exact allNode3RPA ${R} p l x m y r`),
c('Ordnode.all_node4L',`intro α p l x m y r
exact allNode4LPA ${R} p l x m y r`),
c('Ordnode.all_node4R',`intro α p l x m y r
exact allNode4RPA ${R} p l x m y r`),
c('Ordnode.all_rotateL',`intro α p l x r
exact allRotateLPA ${R} p l x r`),
c('Ordnode.all_rotateR',`intro α p l x r
exact allRotateRPA ${R} p l x r`),
c("Ordnode.all_balance'",`intro α p l x r
exact allBalanceTraversePA ${R} p l x r`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-all',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native finite Ordnode universal and existential traversal through PA-indexed inorder membership. Predicate transport and preservation of element properties under verified finite single/double rotations, dual and full balance.'})
