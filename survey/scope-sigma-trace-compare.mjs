import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListSigmaResidual','ScopeListBasicSublist','ScopeListSigmaErase','ScopeListSigmaFirst','ScopeListSigmaTrace']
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

add('eraseHeadHit','kerase_cons_eq',dec+'∀ {a:α} {p:Sigma β} {l:List (Sigma β)},a=p.1→List.kerase a (p::l)=l','intro α β inst a p l e','exact sigmaEraseConsHitPA shift unshift zero a p l e')
add('eraseHeadMiss','kerase_cons_ne',dec+'∀ {a:α} {p:Sigma β} {l:List (Sigma β)},a≠p.1→List.kerase a (p::l)=p::List.kerase a l','intro α β inst a p l e','exact sigmaEraseConsMissPA shift unshift zero a p l e')
add('lookupHeadHit','lookupAll_cons_eq',dec+'∀ (l:List (Sigma β)) (a:α) (b:β a),List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l','intro α β inst l a b','exact sigmaLookupConsHitPA shift zero a b l')
add('lookupHeadMiss','lookupAll_cons_ne',dec+'∀ (l:List (Sigma β)) {a:α} (p:Sigma β),a≠p.1→List.lookupAll a (p::l)=List.lookupAll a l','intro α β inst l a p e','exact sigmaLookupConsMissPA shift zero a p l e')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-trace',sharedReceipt:'list-sort-insert-core',host,cases,description:'Whole original dependent Sigma boundary deletion and lookup-all laws through complete arithmetic-index trace: native deletion at actual first key index, preceding-key exclusion, and filtered enumeration of all dependent-matching payload positions by PA zero/successor witness transport. Not bare recursive definitional equalities.'})
