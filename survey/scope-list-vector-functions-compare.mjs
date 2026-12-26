import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')+'\n'+read('survey/ScopeListRotateSlow.lean.inc')+'\n'+read('survey/ScopeListRotateRel.lean.inc')+'\n'+read('survey/ScopeListRotateMap.lean.inc')+'\n'+read('survey/ScopeListRotateNodup.lean.inc')+'\n'+read('survey/ScopeListVectorIndexes.lean.inc')+'\n'+read('survey/ScopeListRotateReverse.lean.inc')+'\n'+read('survey/ScopeListVectorFunctions.lean.inc')
const cases=[
  [
    "list_ofFn",
    "List.Vector.toList_ofFn",
    "∀ {α:Type u} {n:Nat} (f:Fin n→α),(Peanlib.ScopeListSum.vecOfFn f).toList=List.ofFn f",
    "\n  intro α n f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecOfFnListPA len outside shift unshift zero n f"
  ],
  [
    "get_ofFn",
    "List.Vector.get_ofFn",
    "∀ {α:Type u} {n:Nat} (f:Fin n→α) (i:Fin n),(Peanlib.ScopeListSum.vecOfFn f).get i=f i",
    "\n  intro α n f i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecOfFnGetValue shift unshift zero n f i"
  ],
  [
    "ofFn_get",
    "List.Vector.ofFn_get",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n),Peanlib.ScopeListSum.vecOfFn (fun i=>v.get i)=v",
    "\n  intro α n v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecOfFnInverse outside shift unshift zero v"
  ],
  [
    "tail_fn",
    "List.Vector.tail_ofFn",
    "∀ {α:Type u} {n:Nat} (f:Fin (n+1)→α),(Peanlib.ScopeListSum.vecOfFn f).tail=Peanlib.ScopeListSum.vecOfFn (fun i:Fin n=>f i.succ)",
    "\n  intro α n f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecOfFnTail outside shift unshift zero f"
  ],
  [
    "head_fn",
    "List.Vector.head_ofFn",
    "∀ {α:Type u} {n:Nat} (f:Fin (n+1)→α),(Peanlib.ScopeListSum.vecOfFn f).head=f (Peanlib.ScopeListSum.vecZeroIdx n)",
    "\n  intro α n f\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecOfFnHead shift unshift zero f"
  ],
  [
    "tail_val",
    "List.Vector.tail_val",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.tail.val=v.val.tail",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecTailListValue len outside shift v"
  ],
  [
    "tail_nil",
    "List.Vector.tail_nil",
    "∀ {α:Type u},(@List.Vector.nil α).tail=List.Vector.nil",
    "\n  intro α\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))"
  ],
  [
    "tail_list",
    "List.Vector.toList_tail",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n),v.tail.toList=v.toList.tail",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecTailListValue len outside shift v"
  ],
  [
    "rev_list",
    "List.Vector.toList_reverse",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α n},(Peanlib.ScopeListSum.vecReverse v).toList=v.toList.reverse",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have comp : VecComplement := by\n    intro n i j e bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact comp n i j e bad\n  exact vecReverseListPA len outside comp v"
  ],
  [
    "rev_rev",
    "List.Vector.reverse_reverse",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α n},Peanlib.ScopeListSum.vecReverse (Peanlib.ScopeListSum.vecReverse v)=v",
    "\n  intro α n v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecReverseInv outside v"
  ],
  [
    "last",
    "List.Vector.last_def",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α (n+1)},v.last=v.get (Fin.last n)",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have comp : VecComplement := by\n    intro n i j e bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact comp n i j e bad\n  exact vecLastDefPA len comp v"
  ],
  [
    "rev_head",
    "List.Vector.reverse_get_zero",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α (n+1)},(Peanlib.ScopeListSum.vecReverse v).head=v.last",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have comp : VecComplement := by\n    intro n i j e bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact comp n i j e bad\n  exact vecReverseHead len zero comp v"
  ],
  [
    "map2_nil",
    "List.Vector.map₂_nil",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ),Peanlib.ScopeListSum.vecMapTwo f List.Vector.nil List.Vector.nil=List.Vector.nil",
    "\n  intro α β γ f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoNil outside f"
  ],
  [
    "map2_cons",
    "List.Vector.map₂_cons",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (a:α) (v:List.Vector α n) (b:β) (r:List.Vector β n) (f:α→β→γ),Peanlib.ScopeListSum.vecMapTwo f (List.Vector.cons a v) (List.Vector.cons b r)=List.Vector.cons (f a b) (Peanlib.ScopeListSum.vecMapTwo f v r)",
    "\n  intro α β γ n a v b r f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMapTwoCons len outside shift unshift zero a v b r f"
  ],
  [
    "rep_succ",
    "List.Vector.replicate_succ",
    "∀ {α:Type u} {n:Nat} (a:α),Peanlib.ScopeListSum.vecReplicate (n+1) a=List.Vector.cons a (Peanlib.ScopeListSum.vecReplicate n a)",
    "\n  intro α n a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecRepSucc len outside shift unshift zero a"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-functions",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite index-domain and successor/predecessor graph for actual arbitrary-universe vector tabulation, tail and reverse. Exact native Fin.foldr/list-vector pointwise correspondence, clean whole ofFn/reverse/map₂/replicate computations; original source types freshly checked."})
