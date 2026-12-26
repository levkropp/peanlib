import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix','ScopeListBasicReverse','ScopeWSeqToList']
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>{const x=read('survey/'+f+'.lean.inc');return f==='ScopeWSeqToList'?core+'\n'+x:x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqToList\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.WSeq."+name;return ['wseq_list_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('toList_ofList',`∀ {α:Type u} (l:List α),l∈toListCF (weakOfListCF ${R} l)`,`intro α l
exact toListOfListPA ${R} l`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'wseq-oflist',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual full native weak-sequence toList round trip as a finite successful computation witness, concrete state transition trace length and reverse accumulator certified by first-order PA finite list bounds, no arbitrary stream extensionality.'})
