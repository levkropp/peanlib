import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix','ScopeSeqPairwise']
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqPrefix Peanlib.SeqPairwise\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_pair_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('Pairwise.cons',null,`intro α R hd tl hh ht
exact consPairPA ${R} hh ht`),
c('Pairwise.cons_elim',null,`intro α R hd tl h
exact consElimPA ${R} h`),
c('Pairwise_cons_nil',null,`intro α R hd
exact consNilPA ${R}`),
c('Pairwise_cons_cons_head',null,`intro α R hd x tl h
exact consConsHeadPA ${R} h`),
c('Pairwise.cons_cons_of_trans',null,`intro α R inst hd x tl hh ht
exact consConsTransPA ${R} hh ht`),
c('Pairwise_tail',null,`intro α R s h
exact pairTailPA ${R} h`),
c('Pairwise_drop',null,`intro α R s h n
exact pairDropPA ${R} h n`),
c('take_all',null,`intro α s p h n x hx
exact allTakePA ${R} h hx`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'seq-pairwise',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native Seq pairwise observation relation over ordered finite indices, successor bound transport and finite take All membership through checked first-order PA index arithmetic; no infinite stream extensionality.'})
