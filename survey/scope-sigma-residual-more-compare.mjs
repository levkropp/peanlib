import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListSigmaResidual','ScopeListSigmaResidualMore']
const host=('import Mathlib.Data.List.Sigma\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['sigma_res_'+id,'List.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'

add('mapOne','NodupKeys.map₁','∀ {α:Type u} {δ:Type v} {γ:Type w} (f:α→δ),Function.Injective f→∀ {l:List (Sigma (fun _:α=>γ))},l.NodupKeys→(l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).NodupKeys','intro α δ γ f inj l h','exact sigmaMap1NodupPA shift unshift zero f inj l h')
add('mapTwoKeys','map₂_keys','∀ {α:Type u} {β:α→Type v} {γ:α→Type w} (f:(a:α)→β a→γ a) (l:List (Sigma β)),(l.map (Sigma.map id f)).keys=l.keys','intro α β γ f l','exact sigmaMap2KeysPA shift unshift zero f l')
add('mapTwoNodup','NodupKeys.map₂','∀ {α:Type u} {β:α→Type v} {γ:α→Type w} (f:(a:α)→β a→γ a) (l:List (Sigma β)),l.NodupKeys→(l.map (Sigma.map id f)).NodupKeys','intro α β γ f l h','exact sigmaMap2NodupPA shift unshift zero f l h')
add('permKeys','perm_nodupKeys',ctx+'∀ {l r:List (Sigma β)},l.Perm r→(l.NodupKeys↔r.NodupKeys)','intro α β l r h','exact sigmaPermKeysPA shift unshift zero h')
add('memExt','mem_ext',ctx+'∀ {l r:List (Sigma β)},l.Nodup→r.Nodup→(∀ p:Sigma β,p∈l↔p∈r)→l.Perm r','intro α β l r nl nr h','exact sigmaPermExtPA shift unshift zero l r nl nr h')
add('flattenKeys','nodupKeys_flatten',ctx+'∀ {L:List (List (Sigma β))},L.flatten.NodupKeys↔(∀ l∈L,l.NodupKeys)∧List.Pairwise List.Disjoint (L.map List.keys)','intro α β L','exact sigmaNodupFlattenPA shift unshift zero L')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-residual-more',sharedReceipt:'list-sort-insert-core',host,cases,description:'Whole original dependent Sigma list map, finite key permutation, no-duplicate and flatten relations certified by PA indexed read, finite membership and nodup transport. Generic carrier and dependent payload families retained; no extra decidability hypothesis.'})
