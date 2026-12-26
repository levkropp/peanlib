import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListSigmaResidual','ScopeListBasicSublist','ScopeListSigmaErase','ScopeListSigmaFirst']
const host=('import Mathlib.Data.List.Sigma\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.style.haveILetI false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['sigma_res_'+id,'List.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'

const dec='∀ {α:Type u} {β:α→Type v} [DecidableEq α],'

const outside='  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
add('headLookup','head?_lookupAll',dec+'∀ (a:α) (l:List (Sigma β)),(List.lookupAll a l).head?=List.dlookup a l','intro α β inst a l','exact sigmaHeadLookupPA shift unshift zero a l')
add('dlookupHit','dlookup_cons_eq',dec+'∀ (l:List (Sigma β)) (a:α) (b:β a),List.dlookup a (Sigma.mk a b::l)=some b','intro α β inst l a b','exact sigmaDlookupHitPA shift unshift zero a b l')
add('dlookupMiss','dlookup_cons_ne',dec+'∀ (l:List (Sigma β)) {a:α} (p:Sigma β),a≠p.1→List.dlookup a (p::l)=List.dlookup a l','intro α β inst l a p e','exact sigmaDlookupMissPA shift unshift zero a p l e')
add('dlookupInsert','dlookup_kinsert',dec+'∀ {a:α} {b:β a} (l:List (Sigma β)),List.dlookup a (List.kinsert a b l)=some b','intro α β inst a b l','exact sigmaDlookupHitPA shift unshift zero a b (List.kerase a l)')
add('keysAppend','keys_append',ctx+'∀ {l r:List (Sigma β)},(l++r).keys=l.keys++r.keys','intro α β l r','have outside : BasicOutside := by\n  intro n i h bad\n  apply Replay.exportedNegative\n  intro _ rest\n  apply rest\n  intro law _\n  exact law n i h bad\nexact sigmaMapAppendIndexPA shift unshift zero outside Sigma.fst l r')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-first',sharedReceipt:'list-sort-insert-core',host,cases,description:'Complete native first matching dependent lookup characterized by PA finite index and lower-index exclusion, and matching lookup-all head. Both directions preserved for arbitrary finite input, actual first index zero/successor transport. Native key append uses PA index partition and indexed output equality.'})
