import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListMap2Graph']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.Map2\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['map2_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]


const cases=[
  [
    "List.map₂Left'_nil_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (as:List α),List.map₂Left' f as []=(as.map (fun a=>f a none),[])",
    "α β γ f as",
    "exact m2PrimNilPA shift unshift zero f as"
  ],
  [
    "List.map₂Right'_nil_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (bs:List β),List.map₂Right' f [] bs=(bs.map (f none),[])",
    "α β γ f bs",
    "exact m2PrimNilPA shift unshift zero (flip f) bs"
  ],
  [
    "List.map₂Right'_nil_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (as:List α),List.map₂Right' f as []=([],as)",
    "α β γ f as",
    "exact m2PrimEmptyPA shift unshift zero (flip f) as"
  ],
  [
    "List.map₂Right'_nil_cons",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (b:β) (bs:List β),List.map₂Right' f [] (b::bs)=(f none b::bs.map (f none),[])",
    "α β γ f b bs",
    "exact m2PrimNilPA shift unshift zero (flip f) (b::bs)"
  ],
  [
    "List.map₂Right'_cons_cons",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right' f (a::as) (b::bs)=(f (some a) b::(List.map₂Right' f as bs).1,(List.map₂Right' f as bs).2)",
    "α β γ f a as b bs",
    "exact m2PrimConsPA shift unshift zero (flip f) b a bs as"
  ],
  [
    "List.nil_zipWith",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List β),List.zipWith f [] l=[]",
    "α β γ f l",
    "exact m2ZipNilLeftPA shift zero f l"
  ],
  [
    "List.zipWith_nil",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α),List.zipWith f l []=[]",
    "α β γ f l",
    "exact m2ZipNilRightPA shift zero f l"
  ],
  [
    "List.zipWith_flip",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (as:List α) (bs:List β),List.zipWith (flip f) bs as=List.zipWith f as bs",
    "α β γ f as bs",
    "exact m2ZipFlipPA shift unshift zero f as bs"
  ],
  [
    "List.zipLeft'_nil_right",
    "∀ {α:Type u} {β:Type v} (as:List α),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as ([]:List β)=(as.map (fun a=>(a,none)),[])",
    "α β as",
    "exact m2PrimNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as"
  ],
  [
    "List.zipLeft'_nil_left",
    "∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) ([]:List α) bs=([],bs)",
    "α β bs",
    "exact m2PrimEmptyPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) bs"
  ],
  [
    "List.zipLeft'_cons_nil",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) (a::as) ([]:List β)=((a,none)::as.map (fun a=>(a,none)),[])",
    "α β a as",
    "exact m2PrimNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) (a::as)"
  ],
  [
    "List.zipLeft'_cons_cons",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) (a::as) (b::bs)=((a,some b)::(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).1,(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).2)",
    "α β a as b bs",
    "exact m2PrimConsPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) a b as bs"
  ],
  [
    "List.zipRight'_nil_left",
    "∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) bs=(bs.map (fun b=>(none,b)),[])",
    "α β bs",
    "exact m2PrimNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs"
  ],
  [
    "List.zipRight'_nil_right",
    "∀ {α:Type u} {β:Type v} (as:List α),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as ([]:List β)=([],as)",
    "α β as",
    "exact m2PrimEmptyPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) as"
  ],
  [
    "List.zipRight'_nil_cons",
    "∀ {α:Type u} {β:Type v} (b:β) (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) (b::bs)=((none,b)::bs.map (fun b=>(none,b)),[])",
    "α β b bs",
    "exact m2PrimNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) (b::bs)"
  ],
  [
    "List.zipRight'_cons_cons",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) (a::as) (b::bs)=((some a,b)::(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).1,(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).2)",
    "α β a as b bs",
    "exact m2PrimConsPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) b a bs as"
  ],
  [
    "List.map₂Left_nil_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (as:List α),List.map₂Left f as []=as.map (fun a=>f a none)",
    "α β γ f as",
    "exact m2LeftNilPA shift unshift zero f as"
  ],
  [
    "List.map₂Left_eq_map₂Left'",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (as:List α) (bs:List β),List.map₂Left f as bs=(List.map₂Left' f as bs).fst",
    "α β γ f as bs",
    "exact m2PrimEqPA shift unshift zero f as bs"
  ],
  [
    "List.map₂Right_nil_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (bs:List β),List.map₂Right f [] bs=bs.map (f none)",
    "α β γ f bs",
    "exact m2LeftNilPA shift unshift zero (flip f) bs"
  ],
  [
    "List.map₂Right_nil_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (as:List α),List.map₂Right f as []=[]",
    "α β γ f as",
    "exact m2LeftEmptyPA shift zero (flip f) as"
  ],
  [
    "List.map₂Right_nil_cons",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (b:β) (bs:List β),List.map₂Right f [] (b::bs)=f none b::bs.map (f none)",
    "α β γ f b bs",
    "exact m2LeftNilPA shift unshift zero (flip f) (b::bs)"
  ],
  [
    "List.map₂Right_cons_cons",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right f (a::as) (b::bs)=f (some a) b::List.map₂Right f as bs",
    "α β γ f a as b bs",
    "exact m2LeftConsPA shift unshift zero (flip f) b a bs as"
  ],
  [
    "List.map₂Right_eq_map₂Right'",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α → β → γ) (as:List α) (bs:List β),List.map₂Right f as bs=(List.map₂Right' f as bs).fst",
    "α β γ f as bs",
    "exact m2PrimEqPA shift unshift zero (flip f) bs as"
  ],
  [
    "List.zipLeft_nil_right",
    "∀ {α:Type u} {β:Type v} (as:List α),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as ([]:List β)=as.map (fun a=>(a,none))",
    "α β as",
    "exact m2LeftNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as"
  ],
  [
    "List.zipLeft_nil_left",
    "∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) ([]:List α) bs=[]",
    "α β bs",
    "exact m2LeftEmptyPA shift zero (fun a:α=>fun b:Option β=>(a,b)) bs"
  ],
  [
    "List.zipLeft_cons_nil",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) (a::as) ([]:List β)=(a,none)::as.map (fun a=>(a,none))",
    "α β a as",
    "exact m2LeftNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) (a::as)"
  ],
  [
    "List.zipLeft_cons_cons",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) (a::as) (b::bs)=(a,some b)::List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as bs",
    "α β a as b bs",
    "exact m2LeftConsPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) a b as bs"
  ],
  [
    "List.zipLeft_eq_zipLeft'",
    "∀ {α:Type u} {β:Type v} (as:List α) (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as bs=(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).fst",
    "α β as bs",
    "exact m2PrimEqPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as bs"
  ],
  [
    "List.zipRight_nil_left",
    "∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) bs=bs.map (fun b=>(none,b))",
    "α β bs",
    "exact m2LeftNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs"
  ],
  [
    "List.zipRight_nil_right",
    "∀ {α:Type u} {β:Type v} (as:List α),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as ([]:List β)=[]",
    "α β as",
    "exact m2LeftEmptyPA shift zero (fun b:β=>fun a:Option α=>(a,b)) as"
  ],
  [
    "List.zipRight_nil_cons",
    "∀ {α:Type u} {β:Type v} (b:β) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) (b::bs)=(none,b)::bs.map (fun b=>(none,b))",
    "α β b bs",
    "exact m2LeftNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) (b::bs)"
  ],
  [
    "List.zipRight_cons_cons",
    "∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) (a::as) (b::bs)=(some a,b)::List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as bs",
    "α β a as b bs",
    "exact m2LeftConsPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) b a bs as"
  ],
  [
    "List.zipRight_eq_zipRight'",
    "∀ {α:Type u} {β:Type v} (as:List α) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as bs=(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).fst",
    "α β as bs",
    "exact m2PrimEqPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs as"
  ]
].map(x=>c(...x))
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-map2-graph",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native padded zip and remainder enumeration, complete checked PA indexed output reads and lengths, synchronized flip and alias transports. Exact full native source types."})
