import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const modules=['ScopeListNodupIndexBase','ScopeListNodupIndex','ScopeListNodupAppendMap','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListSigmaResidual']
const host=('import Mathlib.Data.List.Sigma\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n'+modules.map(m=>read('survey/'+m+'.lean.inc')).join('\n')).replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const base=read('survey/scope-list-nodup-index-compare.mjs')
// The same actual checked index law is used by all prior native List indexed gates.
const sample=JSON.parse('"'+base.match(/"\\n  intro α l\\n  have shift : VecShift := by[\s\S]*?\\n  exact nodupInjectivePA shift unshift zero strict l"/u)[0].slice(1,-1)+'"')
const projections=sample.slice(sample.indexOf('  have shift'),sample.indexOf('  exact nodupInjectivePA'))
const cases=[]
function add(id,source,type,intro,proof,strict=false){const p=strict?projections:projections.slice(0,projections.indexOf('  have strict'));cases.push(['sigma_res_'+id,'List.'+source,type,'\n  '+intro+'\n'+p+'  '+proof.replaceAll('\n','\n  ')])}
const ctx='∀ {α:Type u} {β:α→Type v},'
add('memBack','mem_keys_of_mem',ctx+'∀ {p:Sigma β} {l:List (Sigma β)},p∈l→p.1∈l.keys','intro α β p l h','exact sigmaKeyBackPA shift unshift zero h')
add('memOrigin','exists_of_mem_keys',ctx+'∀ {a:α} {l:List (Sigma β)},a∈l.keys→∃ b:β a,Sigma.mk a b∈l','intro α β a l h','exact (sigmaKeyMemPA shift unshift zero a l).mp h')
add('memIff','mem_keys',ctx+'∀ {a:α} {l:List (Sigma β)},a∈l.keys↔∃ b:β a,Sigma.mk a b∈l','intro α β a l','exact sigmaKeyMemPA shift unshift zero a l')
add('notMem','notMem_keys',ctx+'∀ {a:α} {l:List (Sigma β)},a∉l.keys↔∀ b:β a,Sigma.mk a b∉l','intro α β a l','exact sigmaKeyNoPA shift unshift zero a l')
add('neKey','ne_key',ctx+'∀ {a:α} {l:List (Sigma β)},a∉l.keys↔∀ p:Sigma β,p∈l→a≠p.1','intro α β a l','exact sigmaKeyNePA shift unshift zero a l')
add('pair','nodupKeys_iff_pairwise',ctx+'∀ {l:List (Sigma β)},l.NodupKeys↔List.Pairwise (fun p q:Sigma β=>p.1≠q.1) l','intro α β l','exact sigmaNodupPairPA shift unshift zero l')
add('pairNe','NodupKeys.pairwise_ne',ctx+'∀ {l:List (Sigma β)},l.NodupKeys→List.Pairwise (fun p q:Sigma β=>p.1≠q.1) l','intro α β l h','exact (sigmaNodupPairPA shift unshift zero l).mp h')
add('cons','nodupKeys_cons',ctx+'∀ {p:Sigma β} {l:List (Sigma β)},(p::l).NodupKeys↔p.1∉l.keys∧l.NodupKeys','intro α β p l','exact sigmaNodupConsPA shift unshift zero p l')
add('headAbsent','notMem_keys_of_nodupKeys_cons',ctx+'∀ {p:Sigma β} {l:List (Sigma β)},(p::l).NodupKeys→p.1∉l.keys','intro α β p l h','exact ((sigmaNodupConsPA shift unshift zero p l).mp h).1')
add('tailNodup','nodupKeys_of_nodupKeys_cons',ctx+'∀ {p:Sigma β} {l:List (Sigma β)},(p::l).NodupKeys→l.NodupKeys','intro α β p l h','exact ((sigmaNodupConsPA shift unshift zero p l).mp h).2')
add('fstEq','NodupKeys.eq_of_fst_eq',ctx+'∀ {l:List (Sigma β)},l.NodupKeys→∀ {p q:Sigma β},p∈l→q∈l→p.1=q.1→p=q','intro α β l nd p q hp hq e','exact sigmaKeyEqPA shift unshift zero strict l nd hp hq e',true)
add('mkEq','NodupKeys.eq_of_mk_mem',ctx+'∀ {a:α} {b c:β a} {l:List (Sigma β)},l.NodupKeys→Sigma.mk a b∈l→Sigma.mk a c∈l→b=c','intro α β a b c l nd hb hc','exact sigmaKeyMkEqPA shift unshift zero strict a b c l nd hb hc',true)
add('singleton','nodupKeys_singleton',ctx+'∀ p:Sigma β,[p].NodupKeys','intro α β p','exact (sigmaNodupConsPA shift unshift zero p []).mpr ⟨(fun h=>nomatch h),List.Pairwise.nil⟩')
add('sublist','NodupKeys.sublist',ctx+'∀ {l r:List (Sigma β)},l.Sublist r→r.NodupKeys→l.NodupKeys','intro α β l r h nd','exact sigmaKeySubPA shift unshift zero h nd')
add('nodup','NodupKeys.nodup',ctx+'∀ {l:List (Sigma β)},l.NodupKeys→l.Nodup','intro α β l h','exact nodupMapOfPA shift unshift zero Sigma.fst l h')
add('middle','nodupKeys_middle',ctx+'∀ {l r:List (Sigma β)} {p:Sigma β},(l++p::r).NodupKeys↔(p::(l++r)).NodupKeys','intro α β l r p','exact sigmaKeyMiddlePA shift unshift zero p l r')
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'sigma-residual',sharedReceipt:'list-sort-insert-core',host,cases,description:'Full original dependent Sigma key membership and no-duplicate key relations through actual PA finite index bounds and predecessor/successor transport. Dependent key equality uses PA strict index separation and exact indexed read injectivity; no decidability, extensionality or narrowed carrier assumptions added.'})
