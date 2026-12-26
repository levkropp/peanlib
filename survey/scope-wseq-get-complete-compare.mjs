import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicEndRead','ScopeSeqPrefix','ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqFinite','ScopeComputationLength','ScopeComputationMapFinite','ScopeWSeqClean','ScopeWSeqHeadFinite','ScopeWSeqFlattenTerm','ScopeWSeqMembership','ScopeWSeqGetComplete']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const oldType=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const traceHelper=read('survey/ScopeComputationBindCore.lean.inc').split('theorem traceShiftCF')[1].split('theorem nextStableCF')[0]
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',oldType):f==='ScopeWSeqClean'?core+'\n'+x:x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.WSeqMembership Peanlib.WSeqGetComplete\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.WSeq."+name;return ['wseq_mem_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('exists_get?_of_mem',`∀ {α:Type u} {s:WSeq α} {a:α},a∈s→∃ n,some a∈Peanlib.WSeqClean.getCF s n`,`intro α s a h
exact getOfMemPA ${R} h`),
c('exists_dropn_of_mem',`∀ {α:Type u} {s:WSeq α} {a:α},a∈s→∃ n t,some (a,t)∈destructCF (dropCF s n)`,`intro α s a h
obtain ⟨n,hn⟩:=getOfMemPA ${R} h
obtain ⟨o,ho,eq⟩:=Peanlib.ComputationMapFinite.memOfMapPA (Peanlib.SeqFinite.findCert ${R}) hn
cases o with
| none=>nomatch eq
| some p=>
  have e:p.1=a:=Option.some.inj eq
  exact ⟨n,p.2,e ▸ ho⟩`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfinite_da49c26972aa3914',cohort:'wseq-get-complete',sharedReceipt:'seq-finite',host,cases,description:'Completeness of native WSeq logical element indexing: certified strict finite tick decreases and least-marker provenance allow induction over actual finite observation witness; no infinite extensional inference.'})
