import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendNilRightPA')[1].split('end Peanlib.ScopeListSum')[0]
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendNilRightPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\n'+read('survey/ScopeOrdnodeMinMax.lean.inc')+'\n'+read('survey/ScopeOrdnodeSplit.lean.inc')+'\nuniverse u\nopen Peanlib.OrdnodeTraverse\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,proof)=>['ordnode_split_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Ordnode.splitMin_eq',`intro α s l x r
exact splitMinPA ${R} s l x r`),
c('Ordnode.splitMax_eq',`intro α s l x r
exact splitMaxPA ${R} s l x r`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-split',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual finite-tree extremal lookup as first/last inorder finite sequence, verified PA-indexed append and reversal transport, predicate preservation and mirrored native min/max optional outputs.'})
