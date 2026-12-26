import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicEndRead','ScopeSeqPrefix','ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqFinite','ScopeComputationLength','ScopeComputationMapFinite','ScopeWSeqClean','ScopeWSeqHeadFinite','ScopeWSeqFlattenTerm','ScopeWSeqMembership']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const oldType=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const traceHelper=read('survey/ScopeComputationBindCore.lean.inc').split('theorem traceShiftCF')[1].split('theorem nextStableCF')[0]
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',oldType):f==='ScopeWSeqClean'?core+'\n'+x:x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.WSeqMembership\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.WSeq."+name;return ['wseq_mem_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('mem_of_mem_tail',`∀ {α:Type u} {s:WSeq α} {a:α},a∈tailCF s→a∈s`,`intro α s a h
exact memOfTailPA ${R} h`),
c('mem_of_mem_dropn',`∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},a∈dropCF s n→a∈s`,`intro α s a n h
exact memOfDropPA ${R} h`),
c('get?_mem',`∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},some a∈Peanlib.WSeqClean.getCF s n→a∈s`,`intro α s a n h
exact Peanlib.WSeqMembership.getMemPA ${R} h`),
c('destruct_some_of_destruct_tail_some',`∀ {α:Type u} {s:WSeq α} {a:α×WSeq α},some a∈destructCF (tailCF s)→∃ a',some a'∈destructCF s`,`intro α s a h
exact destructSomeOfTailSomePA ${R} h`),
c('head_some_of_head_tail_some',`∀ {α:Type u} {s:WSeq α} {a:α},some a∈headCF (tailCF s)→∃ a',some a'∈headCF s`,`intro α s a h
exact headSomeOfTailSomePA ${R} h`),
c('head_some_of_get?_some',`∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},some a∈Peanlib.WSeqClean.getCF s n→∃ a',some a'∈headCF s`,`intro α s a n h
exact headSomeOfGetSomePA ${R} h`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfinite_da49c26972aa3914',cohort:'wseq-membership',sharedReceipt:'seq-finite',host,cases,description:'Actual native original weak sequence output membership and tail/skip provenance: certified finite earliest successful result, PA finite bounds and native clean corecursor read origin through flatten/destruct, no stream extensional equality.'})
