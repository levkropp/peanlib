import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListLookmap','ScopeListSigmaResidual','ScopeListBasicSublist','ScopeListSigmaErase','ScopeListSigmaReplace']
const host=('import Mathlib.Data.List.Sigma\nimport Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Lookmap\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.style.haveILetI false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['sigma_res_'+id,'List.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'

const dec='∀ {α:Type u} {β:α→Type v} [DecidableEq α],'
add('replaceAbsent','kreplace_of_forall_not',dec+'∀ (a:α) (b:β a) {l:List (Sigma β)},(∀ c:β a,Sigma.mk a c∉l)→List.kreplace a b l=l','intro α β inst a b l h','exact sigmaReplaceAbsentPA shift unshift zero a b l h')
add('replaceSelf','kreplace_self',dec+'∀ {a:α} {b:β a} {l:List (Sigma β)},l.NodupKeys→Sigma.mk a b∈l→List.kreplace a b l=l','intro α β inst a b l nd h','exact sigmaReplaceSelfPA shift unshift zero strict a b l nd h',true)
add('replaceKeys','keys_kreplace',dec+'∀ (a:α) (b:β a) (l:List (Sigma β)),(List.kreplace a b l).keys=l.keys','intro α β inst a b l','exact sigmaReplaceKeysPA shift unshift zero a b l')
add('replaceNodup','kreplace_nodupKeys',dec+'∀ (a:α) (b:β a) {l:List (Sigma β)},(List.kreplace a b l).NodupKeys↔l.NodupKeys','intro α β inst a b l','exact sigmaReplaceNodupPA shift unshift zero a b l')
add('unionErase','kunion_kerase',dec+'∀ {a:α} {l r:List (Sigma β)},List.kunion (List.kerase a l) (List.kerase a r)=List.kerase a (List.kunion l r)','intro α β inst a l r','exact sigmaUnionErasePA shift unshift zero a l r')
add('unionPerm','Perm.kunion_right',dec+'∀ {l r:List (Sigma β)},l.Perm r→∀ q:List (Sigma β),(List.kunion l q).Perm (List.kunion r q)','intro α β inst l r p q','exact sigmaUnionPermPA shift unshift zero p q')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-replace',sharedReceipt:'list-sort-insert-core',host,cases,description:'First-key dependent replacement and finite union under permutation and erasure, through actual PA certified Array-backed first-hit scan, native key equality and commuting first-key deletion theorem. Full dependent source types with supplied DecidableEq retained.'})
