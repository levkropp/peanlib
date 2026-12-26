import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListLookmap','ScopeListSigmaResidual','ScopeListBasicSublist','ScopeListSigmaErase','ScopeListSigmaReplace','ScopeListSigmaResidualMore','ScopeAListResidual']
const host=('import Mathlib.Data.List.Sigma\nimport Mathlib.Data.List.AList\nimport Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Lookmap\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.style.haveILetI false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['alist_res_'+id,'AList.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'

const dec='∀ {α:Type u} {β:α→Type v} [DecidableEq α],'

add('memPerm','mem_of_perm',ctx+'∀ {a:α} {l r:AList β},l.entries.Perm r.entries→(a∈l↔a∈r)','intro α β a l r h','exact alistMemPermPA shift unshift zero h')
add('keysSubset','keys_subset_keys_of_entries_subset_entries',ctx+'∀ {l r:AList β},l.entries⊆r.entries→l.keys⊆r.keys','intro α β l r h','exact alistKeysSubsetPA shift unshift zero h')
add('replaceKeys','keys_replace',dec+'∀ (a:α) (b:β a) (l:AList β),(List.kreplace a b l.entries).keys=l.keys','intro α β inst a b l','exact alistReplaceKeysPA shift unshift zero a b l')
add('eraseKeys','keys_erase',dec+'∀ (a:α) (l:AList β),(List.kerase a l.entries).keys=l.keys.erase a','intro α β inst a l','exact alistEraseKeysPA shift unshift zero a l')
add('insertKeys','keys_insert',dec+'∀ {a:α} {b:β a} (l:AList β),(Sigma.mk a b::List.kerase a l.entries).keys=a::l.keys.erase a','intro α β inst a b l','exact alistInsertKeysPA shift unshift zero a b l')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'alist-residual',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native association list dependent key membership, subset and key projection under replace, erase and insert. PA finite index/membership permutation and first-hit array scan, with native key projection of certified first-match deletion. Entire AList carrier retained; proof fields are erased only by stock kernel-definitional conversion of original projections.'})
