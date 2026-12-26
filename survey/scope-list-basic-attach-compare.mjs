import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicElem','ScopeListBasicFilter','ScopeListBasicFinal','ScopeListBasicAttach']
const host='import Mathlib.Data.List.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)
const c=(source,type,intro,proof)=>['basic_final_'+source.replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.filter_attach','∀ {α:Type u} (l:List α) (p:α→Bool),l.attach.filter (fun a=>p a.val)=(l.filter p).attach.map (basicAttachLift l p)','α l p','exact basicFilterAttachPA shift unshift zero l (fun a=>p a.val) p (fun _=>rfl)'),
c("List.filter_attach'",'∀ {α:Type u} (l:List α) (p:{a // a∈l}→Bool) [DecidableEq α],l.attach.filter p=(l.filter (basicAttachPredCF l p)).attach.map (basicAttachLift l (basicAttachPredCF l p))','α l p inst','exact basicFilterAttachPA shift unshift zero l p (basicAttachPredCF l p) (basicAttachPredEqCF l p)')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-basic-attach',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native proof-subtype filters through finite indexed read, clean decidable membership and proof-irrelevant attached element normalization.'})
