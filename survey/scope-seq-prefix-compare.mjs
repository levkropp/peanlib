import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqPrefix\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_prefix_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('le_stable',null,`intro α s m n h e
exact noneStablePA ${R} s m n h e`),
c('ge_stable',null,`intro α s a n m h e
exact someStablePA ${R} s m n h a e`),
c('terminated_stable',null,`intro α s m n h e
exact noneStablePA ${R} s m n h e`),
c('getElem?_take',`∀ {α:Type u} (n k:Nat) (s:Seq α),(s.take k).rotGetOpt n=(if n<k then s.get? n else none)`,`intro α n k s
exact takeReadPA ${R} n k s`),
c('get?_mem_take',null,`intro α s m n h a e
exact readMemTakePA ${R} s m n h a e`),
c('length_take_le',null,`intro α s n
exact takeLenPA ${R} n s`),
c('take_nil',null,`intro α n
exact takeNilPA ${R} n`),
c('terminatedAt_ofList',`∀ {α:Type u} (l:List α),(seqOfListCF ${R} l).TerminatedAt l.length`,`intro α l
exact ofListEndPA ${R} l`),
c('terminates_ofList',`∀ {α:Type u} (l:List α),(seqOfListCF ${R} l).Terminates`,`intro α l
exact ofListTerminatesPA ${R} l`),
c('ofList_injective',`∀ {α:Type u},Function.Injective (seqOfListCF ${R} (α:=α))`,`intro α
exact ofListInjPA ${R}`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'seq-prefix',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native possibly-infinite Seq with only finite indexed observations: first absent state stability, checked PA successor and finite prefix range/index arithmetic, exact list read/membership/length, and constructive native finite list injection/termination.'})
