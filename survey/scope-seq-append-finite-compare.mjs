import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicEndRead','ScopeSeqPrefix','ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqFinite','ScopeComputationLength','ScopeComputationMapFinite','ScopeWSeqClean','ScopeWSeqHeadFinite','ScopeWSeqFlattenTerm','ScopeWSeqMembership','ScopeSeqAppendFinite']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const oldType=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const traceHelper=read('survey/ScopeComputationBindCore.lean.inc').split('theorem traceShiftCF')[1].split('theorem nextStableCF')[0]
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',oldType):f==='ScopeWSeqClean'?core+'\n'+x:x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.WSeqMembership Peanlib.SeqAppendFinite\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_append_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('of_mem_append',`∀ {α:Type u} {s t:Stream'.Seq α} {a:α},a∈appendCF s t→a∈s ∨ a∈t`,`intro α s t a h
obtain ⟨n,e⟩:=h
exact appendOriginPA ${R} s t n a e.symm`),
c('mem_append_left',`∀ {α:Type u} {s t:Stream'.Seq α} {a:α},a∈s→a∈appendCF s t`,`intro α s t a h
exact memAppendLeftPA ${R} s t a h`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfinite_da49c26972aa3914',cohort:'seq-append-finite',sharedReceipt:'seq-finite',host,cases,description:'Actual native Seq append finite observation: certified prefix persistence and index descent, source membership transport by finite append trace. No arbitrary infinite equality or coinductive premise.'})
