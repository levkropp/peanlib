import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicEndRead','ScopeSeqPrefix','ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqFinite','ScopeComputationLength','ScopeComputationMapFinite','ScopeWSeqClean','ScopeWSeqHeadFinite','ScopeWSeqFlattenTerm','ScopeWSeqMembership','ScopeWSeqMembershipConverse']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const oldType=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const traceHelper=read('survey/ScopeComputationBindCore.lean.inc').split('theorem traceShiftCF')[1].split('theorem nextStableCF')[0]
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',oldType):f==='ScopeWSeqClean'?core+'\n'+x:x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.WSeqMembership Peanlib.WSeqMembershipConverse\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.WSeq."+name;return ['wseq_mem_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('eq_or_mem_iff_mem',`∀ {α:Type u} {s:WSeq α} {a b:α} {t:WSeq α},some (b,t)∈destructCF s→(a∈s ↔ a=b ∨ a∈t)`,`intro α s a b t h
exact eqOrMemPA ${R} h`),
c('mem_cons_iff',`∀ {α:Type u} (s:WSeq α) (b:α) {a:α},a∈WSeq.cons b s ↔ a=b ∨ a∈s`,`intro α s b a
exact memConsIffPA ${R} s b a`),
c('mem_cons_of_mem',`∀ {α:Type u} {s:WSeq α} (b:α) {a:α},a∈s→a∈WSeq.cons b s`,`intro α s b a h
exact (memConsIffPA ${R} s b a).mpr (Or.inr h)`),
c('mem_cons',`∀ {α:Type u} (s:WSeq α) (a:α),a∈WSeq.cons a s`,`intro α s a
exact (memConsIffPA ${R} s a a).mpr (Or.inl rfl)`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfinite_da49c26972aa3914',cohort:'wseq-membership-converse',sharedReceipt:'seq-finite',host,cases,description:'Actual native weak sequence finite first-success result partitions real element membership into first and tail; certified finite marker selection and native tick induction, no extensional equality.'})
