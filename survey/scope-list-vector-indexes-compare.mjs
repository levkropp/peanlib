import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')+'\n'+read('survey/ScopeListRotateSlow.lean.inc')+'\n'+read('survey/ScopeListRotateRel.lean.inc')+'\n'+read('survey/ScopeListRotateMap.lean.inc')+'\n'+read('survey/ScopeListRotateNodup.lean.inc')+'\n'+read('survey/ScopeListVectorIndexes.lean.inc')
const cases=[
  [
    "injective",
    "List.Vector.toList_injective",
    "∀ {α:Type u} {n:Nat},Function.Injective (@List.Vector.toList α n)",
    "\n  intro α n a b h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecToListInjective outside a b h"
  ],
  [
    "ext",
    "List.Vector.ext",
    "∀ {α:Type u} {n:Nat} {a b:List.Vector α n},(∀ i:Fin n,a.get i=b.get i)→a=b",
    "\n  intro α n a b h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecExt outside a b h"
  ],
  [
    "length",
    "List.Vector.length_val",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n),v.val.length=n",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecLenValue len v"
  ],
  [
    "mk",
    "List.Vector.mk_toList",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (h:v.toList.length=n),(⟨v.toList,h⟩:List.Vector α n)=v",
    "\n  intro α n v h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  apply vecExt outside\n  intro i\n  cases v\n  rfl"
  ],
  [
    "cons_val",
    "List.Vector.cons_val",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).val=a::v.val",
    "\n  intro α n a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecConsValPA len outside shift zero a v"
  ],
  [
    "eq_cons",
    "List.Vector.eq_cons_iff",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α (n+1)) (r:List.Vector α n),v=List.Vector.cons a r↔v.head=a∧v.tail=r",
    "\n  intro α n a v r\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecEqConsIff zero a v r"
  ],
  [
    "exists_cons",
    "List.Vector.exists_eq_cons",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),∃ a,∃ r:List.Vector α n,v=List.Vector.cons a r",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecExistsCons zero v"
  ],
  [
    "get_list",
    "List.Vector.get_eq_get_toList",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin n),v.get i=v.toList.get (Fin.cast v.property.symm i)",
    "\n  intro α n v i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecGetListPA len v i"
  ],
  [
    "get_tail",
    "List.Vector.get_tail",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin (n-1)),v.tail.get i=v.get ⟨i.val+1,Peanlib.ScopeListSum.vecTailIndex i⟩",
    "\n  intro α n v i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecTailGetValue shift v i"
  ],
  [
    "tail_succ",
    "List.Vector.get_tail_succ",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)) (i:Fin n),v.tail.get i=v.get i.succ",
    "\n  intro α n v i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecTailGetValue shift v i"
  ],
  [
    "get_zero",
    "List.Vector.get_zero",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.get (Peanlib.ScopeListSum.vecZeroIdx n)=v.head",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecHeadValue zero v"
  ],
  [
    "cons_zero",
    "List.Vector.get_cons_zero",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).get (Peanlib.ScopeListSum.vecZeroIdx n)=a",
    "\n  intro α n a v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecConsHeadValue zero a v"
  ],
  [
    "cons_nil",
    "List.Vector.get_cons_nil",
    "∀ {α:Type u} {i:Fin 1} (a:α),(List.Vector.cons a List.Vector.nil).get i=a",
    "\n  intro α i a\n  have single : VecSingle := by\n    intro i h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro single _\n    exact bad (single i h)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecSingleGet single zero a i"
  ],
  [
    "cons_succ",
    "List.Vector.get_cons_succ",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n) (i:Fin n),(List.Vector.cons a v).get i.succ=v.get i",
    "\n  intro α n a v i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecConsSuccValue shift a v i"
  ],
  [
    "tail_single",
    "List.Vector.singleton_tail",
    "∀ {α:Type u} (v:List.Vector α 1),v.tail=List.Vector.nil",
    "\n  intro α v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecTailZero outside v"
  ],
  [
    "empty",
    "List.Vector.toList_empty",
    "∀ {α:Type u} (v:List.Vector α 0),v.toList=[]",
    "\n  intro α v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecEmptyValue outside v"
  ],
  [
    "single_list",
    "List.Vector.toList_singleton",
    "∀ {α:Type u} (v:List.Vector α 1),v.toList=[v.head]",
    "\n  intro α v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecSingletonValue outside zero v"
  ],
  [
    "notemptybool",
    "List.Vector.empty_toList_eq_ff",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.toList.isEmpty=false",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecNonemptyBool zero v"
  ],
  [
    "notempty",
    "List.Vector.not_empty_toList",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),¬v.toList.isEmpty",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  intro h\n  exact Bool.noConfusion ((vecNonemptyBool zero v).symm.trans h)"
  ],
  [
    "head_opt",
    "List.Vector.head?_toList",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.toList.head?=some v.head",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecHeadOpt zero v"
  ],
  [
    "nodup",
    "List.Vector.nodup_iff_injective_get",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α n},v.toList.Nodup↔Function.Injective v.get",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecNodupGetIff len v"
  ],
  [
    "map_list",
    "List.Vector.toList_map",
    "∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).toList=v.toList.map f",
    "\n  intro α n β v f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapListValue len outside v f"
  ],
  [
    "map_head",
    "List.Vector.head_map",
    "∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α (n+1)) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).head=f v.head",
    "\n  intro α n β v f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMapHeadValue len zero v f"
  ],
  [
    "map_tail",
    "List.Vector.tail_map",
    "∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α (n+1)) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).tail=Peanlib.ScopeListSum.vecMap f v.tail",
    "\n  intro α n β v f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecMapTailValue len outside shift v f"
  ],
  [
    "map_elem",
    "List.Vector.getElem_map",
    "∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β) {i:Nat} (hi:i<n),(Peanlib.ScopeListSum.vecMap f v).get ⟨i,hi⟩=f (v.get ⟨i,hi⟩)",
    "\n  intro α n β v f i hi\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMapGet len f v ⟨i,hi⟩"
  ],
  [
    "map_get",
    "List.Vector.get_map",
    "∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β) (i:Fin n),(Peanlib.ScopeListSum.vecMap f v).get i=f (v.get i)",
    "\n  intro α n β v f i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMapGet len f v i"
  ],
  [
    "map_id",
    "List.Vector.map_id",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n),Peanlib.ScopeListSum.vecMap id v=v",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapIdValue len outside v"
  ],
  [
    "rep_get",
    "List.Vector.get_replicate",
    "∀ {α:Type u} {n:Nat} (a:α) (i:Fin n),(Peanlib.ScopeListSum.vecReplicate n a).get i=a",
    "\n  intro α n a i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecRepGet len a i"
  ],
  [
    "map2_get",
    "List.Vector.get_map₂",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (a:List.Vector α n) (b:List.Vector β n) (f:α→β→γ) (i:Fin n),(Peanlib.ScopeListSum.vecMapTwo f a b).get i=f (a.get i) (b.get i)",
    "\n  intro α β γ n a b f i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMapTwoGet len f a b i"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-indexes",host,cases,description:"PA finite vector index-domain partition, shape cardinality and successor/tail correspondence. Native List.Vector subtype realizes actual arbitrary-universe vector data, exact map/replicate/zip computation and source types (normalized computational definitions where needed)."})
