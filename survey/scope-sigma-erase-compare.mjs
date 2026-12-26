import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListSigmaResidual','ScopeListBasicSublist','ScopeListSigmaErase']
const host=('import Mathlib.Data.List.Sigma\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.style.haveILetI false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['sigma_res_'+id,'List.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'

const dec='∀ {α:Type u} {β:α→Type v} [DecidableEq α],'
add('eraseSub','kerase_sublist',dec+'∀ (a:α) (l:List (Sigma β)),(List.kerase a l).Sublist l','intro α β inst a l','exact sigmaEraseSubPA shift unshift zero a l')
add('eraseSplit','exists_of_kerase',dec+'∀ {a:α} {l:List (Sigma β)},a∈l.keys→∃ (b:β a) (pre suf:List (Sigma β)),a∉pre.keys∧l=pre++Sigma.mk a b::suf∧List.kerase a l=pre++suf','intro α β inst a l h','exact sigmaEraseSplitPA shift unshift zero a l h')
add('eraseAppendL','kerase_append_left',dec+'∀ {a:α} {l r:List (Sigma β)},a∈l.keys→List.kerase a (l++r)=List.kerase a l++r','intro α β inst a l r h','exact sigmaEraseAppendLeftPA shift unshift zero a l r h')
add('eraseAppendR','kerase_append_right',dec+'∀ {a:α} {l r:List (Sigma β)},a∉l.keys→List.kerase a (l++r)=l++List.kerase a r','intro α β inst a l r h','exact sigmaEraseAppendRightPA shift unshift zero a l r h')
add('eraseComm','kerase_comm',dec+'∀ (a b:α) (l:List (Sigma β)),List.kerase b (List.kerase a l)=List.kerase a (List.kerase b l)','intro α β inst a b l','exact sigmaEraseCommPA shift unshift zero a b l')
add('eraseErase','kerase_kerase',dec+'∀ {a b:α} {l:List (Sigma β)},List.kerase a (List.kerase b l)=List.kerase b (List.kerase a l)','intro α β inst a b l','exact sigmaEraseCommPA shift unshift zero b a l')
add('lookupSub','lookupAll_sublist',dec+'∀ (a:α) (l:List (Sigma β)),((List.lookupAll a l).map (Sigma.mk a)).Sublist l','intro α β inst a l','exact sigmaLookupSubPA shift unshift zero a l')
add('lookupMem','mem_lookupAll',dec+'∀ {a:α} {b:β a} {l:List (Sigma β)},b∈List.lookupAll a l↔Sigma.mk a b∈l','intro α β inst a b l','exact sigmaLookupMemPA shift unshift zero a b l')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-erase',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native dependent finite key lookup-all and first-key erase. PA strict index embedding certifies every retained payload, with first matching key split and append partition. Commuting erasures follow checked split and preserved key absence, covering arbitrary supplied decidable key equality and dependent payload families without extra assumptions.'})
