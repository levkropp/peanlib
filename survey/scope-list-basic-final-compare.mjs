import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicElem','ScopeListBasicHead','ScopeListBasicFinal']
const host='import Mathlib.Data.List.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)
const c=(source,type,intro,proof)=>['basic_final_'+source.replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.instLawfulIdentityAppendNil_mathlib','∀ {α:Type u}, Std.LawfulIdentity (α:=List α) Append.append []','α','exact @Std.LawfulIdentity.mk (List α) Append.append [] (@Std.Identity.mk _ _ _ Std.LeftIdentity.mk) (@Std.LawfulLeftIdentity.mk _ _ _ _ Std.LeftIdentity.mk (fun l=>basicExtGetPA shift zero l l rfl (fun _ _ _=>rfl))) (@Std.LawfulRightIdentity.mk _ _ _ _ Std.RightIdentity.mk (basicAppendNilRightPA shift zero))'),
c('List.instAssociativeAppend_mathlib','∀ {α:Type u}, Std.Associative (α:=List α) Append.append','α','exact ⟨basicAppendAssocPA shift zero⟩'),
c('List.instLawfulSingleton_mathlib','∀ {α:Type u} [DecidableEq α], LawfulSingleton α (List α)','α inst','constructor\nintro a\nexact basicInsertNegPA shift zero unshift a [] (fun h=>(nomatch h))'),
c('List.singleton_eq','∀ {α:Type u} (x:α), {x}=([x]:List α)','α x','exact basicExtGetPA shift zero [x] [x] rfl (fun _ _ _=>rfl)'),
c('List.doubleton_eq','∀ {α:Type u} [DecidableEq α] {x y:α}, x ≠ y → {x,y}=([x,y]:List α)','α inst x y h','exact basicInsertNegPA shift zero unshift x [y] (fun hm=>h ((basicSingletonMemPA shift unshift zero x y).mp hm))'),
c('List.append_eq_has_append','∀ {α:Type u} {l t:List α}, l.append t=l++t','α l t','exact basicExtGetPA shift zero (l++t) (l++t) rfl (fun _ _ _=>rfl)'),
c('List.bind_eq_flatMap','∀ {α β:Type u} (f:α→List β) (l:List α), l >>= f = l.flatMap f','α β f l','exact basicExtGetPA shift zero (l.flatMap f) (l.flatMap f) rfl (fun _ _ _=>rfl)'),
c('List.map_eq_map','∀ {α β:Type u} (f:α→β) (l:List α), f <$> l = l.map f','α β f l','exact basicExtGetPA shift zero (l.map f) (l.map f) rfl (fun _ _ _=>rfl)'),
c('List.comp_map','∀ {α:Type u} {β:Type v} {γ:Type w} (h:β→γ) (g:α→β) (l:List α),l.map (h∘g)=(l.map g).map h','α β γ h g l','exact basicMapComposePA shift unshift zero h g l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-basic-final',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native list append finite read-partition and map composition; operation notation exact through checked indexed sequence equality and concrete singleton insertion.'})
