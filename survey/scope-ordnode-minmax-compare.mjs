import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeOrdnodeTraverse']
const appendix=read('survey/ScopeListBasicFinal.lean.inc').split('theorem basicAppendNilRightPA')[1].split('end Peanlib.ScopeListSum')[0]
const host=('import Mathlib.Data.Ordmap.Invariants\nimport Mathlib.Data.List.Basic\nimport Replay\n'+inc.slice(0,-1).map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nnamespace Peanlib.ScopeListSum\nuniverse u\ntheorem basicAppendNilRightPA'+appendix+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeOrdnodeTraverse.lean.inc')+'\n'+read('survey/ScopeOrdnodeMinMax.lean.inc')+'\nuniverse u\nopen Peanlib.OrdnodeTraverse\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,proof)=>['ordnode_minmax_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c("Ordnode.findMin'_dual",`intro α t x
exact minDualPA ${R} t x`),
c("Ordnode.findMax'_dual",`intro α t x
exact maxDualPA ${R} t x`),
c('Ordnode.findMin_dual',`intro α t
exact minOptionDualPA ${R} t`),
c('Ordnode.findMax_dual',`intro α t
exact maxOptionDualPA ${R} t`),
c("Ordnode.findMin'_all",`intro α p t x h hx
exact findMinAllPA ${R} p t x h hx`),
c("Ordnode.findMax'_all",`intro α p x t hx h
exact findMaxAllPA ${R} p t x h hx`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'ordnode-minmax',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual finite-tree extremal lookup as first/last inorder finite sequence, verified PA-indexed append and reversal transport, predicate preservation and mirrored native min/max optional outputs.'})
