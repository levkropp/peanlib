import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Sort\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorInsert.lean.inc')+'\n'+read('survey/ScopeListSortInsert.lean.inc')+'\n'+read('survey/ScopeListSortMore.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "ins_nil",
    "List.orderedInsert_nil",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α),List.orderedInsert r a []=[a]",
    "\n  intro α r inst a\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertNilPA shift zero r a"
  ],
  [
    "ins_cons",
    "List.orderedInsert_cons",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a b:α) (l:List α),List.orderedInsert r a (b::l)=if r a b then a::b::l else b::List.orderedInsert r a l",
    "\n  intro α r inst a b l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertConsPA shift zero r a b l"
  ],
  [
    "ins_true",
    "List.orderedInsert_cons_of_le",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] {a b:α} (l:List α),r a b → List.orderedInsert r a (b::l)=a::b::l",
    "\n  intro α r inst a b l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortInsertConsPA shift zero r a b l).trans (if_pos h)"
  ],
  [
    "ins_false",
    "List.orderedInsert_of_not_le",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] {a b:α} (l:List α),¬r a b → List.orderedInsert r a (b::l)=b::List.orderedInsert r a l",
    "\n  intro α r inst a b l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortInsertConsPA shift zero r a b l).trans (if_neg h)"
  ],
  [
    "sort_nil",
    "List.insertionSort_nil",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r],List.insertionSort r []=[]",
    "\n  intro α r inst\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSortNilPA len shift zero r"
  ],
  [
    "sort_cons",
    "List.insertionSort_cons",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α),List.insertionSort r (a::l)=List.orderedInsert r a (List.insertionSort r l)",
    "\n  intro α r inst a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSortConsPA shift zero r a l"
  ],
  [
    "ins_len",
    "List.orderedInsert_length",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (l:List α) (a:α),(List.orderedInsert r a l).length=l.length+1",
    "\n  intro α r inst l a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertLenPA len shift zero r a l"
  ],
  [
    "ins_take_drop",
    "List.orderedInsert_eq_take_drop",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α),List.orderedInsert r a l=List.takeWhile (fun b=>decide (¬r a b)) l++a::List.dropWhile (fun b=>decide (¬r a b)) l",
    "\n  intro α r inst a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertTakeDropPA shift zero r a l"
  ],
  [
    "sort_cons_take_drop",
    "List.insertionSort_cons_eq_take_drop",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α),List.insertionSort r (a::l)=List.takeWhile (fun b=>decide (¬r a b)) (List.insertionSort r l)++a::List.dropWhile (fun b=>decide (¬r a b)) (List.insertionSort r l)",
    "\n  intro α r inst a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortSortConsPA shift zero r a l).trans (sortInsertTakeDropPA shift zero r a (List.insertionSort r l))"
  ],
  [
    "ins_mem",
    "List.mem_orderedInsert",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] {a b:α} {l:List α},a∈List.orderedInsert r b l↔a=b∨a∈l",
    "\n  intro α r inst a b l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertMemPA shift zero r a b l"
  ],
  [
    "ins_map",
    "List.map_orderedInsert",
    "∀ {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [DecidableRel r] [DecidableRel s] (f:α → β) (l:List α) (x:α),(∀ a∈l,r a x↔s (f a) (f x)) → (∀ a∈l,r x a↔s (f x) (f a)) → (List.orderedInsert r x l).map f=List.orderedInsert s (f x) (l.map f)",
    "\n  intro α β r s instR instS f l x _h1 h2\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertMapPA shift zero r s f l x h2"
  ],
  [
    "ins_perm",
    "List.perm_orderedInsert",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α),List.Perm (List.orderedInsert r a l) (a::l)",
    "\n  intro α r inst a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertPermPA shift zero r a l"
  ],
  [
    "ins_count",
    "List.orderedInsert_count",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] [DecidableEq α] (l:List α) (a b:α),(List.orderedInsert r b l).count a=l.count a+(if b=a then 1 else 0)",
    "\n  intro α r inst eq l a b\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertCountPA shift zero r l a b"
  ],
  [
    "sort_perm",
    "List.perm_insertionSort",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (l:List α),List.Perm (List.insertionSort r l) l",
    "\n  intro α r inst l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortPermPA shift zero r l"
  ],
  [
    "sort_mem",
    "List.mem_insertionSort",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] {l:List α} {x:α},x∈List.insertionSort r l↔x∈l",
    "\n  intro α r inst l x\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortMemPA shift zero r x l"
  ],
  [
    "sort_len",
    "List.length_insertionSort",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] (l:List α),(List.insertionSort r l).length=l.length",
    "\n  intro α r inst l\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortLenPA len shift zero r l"
  ],
  [
    "sort_cons_forall",
    "List.insertionSort_cons_of_forall_rel",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] {a:α} {l:List α},(∀ b∈l,r a b) → List.insertionSort r (a::l)=a::List.insertionSort r l",
    "\n  intro α r inst a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortConsForallPA shift zero r a l h"
  ],
  [
    "sort_map",
    "List.map_insertionSort",
    "∀ {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [DecidableRel r] [DecidableRel s] (f:α → β) (l:List α),(∀ a∈l,∀ b∈l,r a b↔s (f a) (f b)) → (List.insertionSort r l).map f=List.insertionSort s (l.map f)",
    "\n  intro α β r s instR instS f l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortMapPA shift zero r s f l h"
  ],
  [
    "ins_sublist",
    "List.sublist_orderedInsert",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] (x:α) (xs:List α),List.Sublist xs (List.orderedInsert r x xs)",
    "\n  intro α r inst x xs\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertSublistPA shift zero r x xs"
  ],
  [
    "pairwise_eq",
    "List.Pairwise.insertionSort_eq",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] {l:List α},List.Pairwise r l → List.insertionSort r l=l",
    "\n  intro α r inst l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortPairwiseEqPA shift zero r l h"
  ],
  [
    "ins_pairwise",
    "List.Pairwise.orderedInsert",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [Std.Total r] [IsTrans α r] (a:α) (l:List α),List.Pairwise r l → List.Pairwise r (List.orderedInsert r a l)",
    "\n  intro α r inst total tr a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertPairwisePA shift zero r a l h"
  ],
  [
    "sort_pairwise",
    "List.pairwise_insertionSort",
    "∀ {α:Type u} (r:α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] (l:List α),List.Pairwise r (List.insertionSort r l)",
    "\n  intro α r inst total tr l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortPairwisePA shift zero r l"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-sort-insert-core",host,cases,description:"PA bounded sorting insertion position/length and true finite index shifts, with native orderedInsert/insertionSort correspondence, permutation, membership, count, map and sortedness at exact original arbitrary carrier source types."})
