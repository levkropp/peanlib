import LevelFlagRust
import Sparse
namespace RustLevelFlags
open KernelLevels SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def bitsOf : Level→Nat
  | .zero => 0
  | .succ a => bitsOf a
  | .max a b | .imax a b => bitsOf a ||| bitsOf b
  | .param _ => 1
  | .mvar _ => 2

/-- Independent semantic occurrence, including named level variables; the
names themselves do not affect cached occurrence bits. -/
def hasLevel : Level→Bool→Bool
  | .zero,_ => false
  | .succ a,m => hasLevel a m
  | .max a b,m | .imax a b,m => hasLevel a m || hasLevel b m
  | .param _,m => !m
  | .mvar _,m => m

theorem level_flags_exact (l : Level) (m : Bool) :
    (bitsOf l).testBit (if m then 1 else 0)=hasLevel l m := by
  induction l <;> simp only [bitsOf,hasLevel,Nat.testBit_or, *]
  all_goals cases m <;> decide

def listBitsOf (ls : List Level) : Nat := (ls.map bitsOf).foldl (·|||·) 0

theorem fold_or_bit (ls : List Nat) (acc i : Nat) :
    (ls.foldl (·|||·) acc).testBit i = (acc.testBit i || ls.any (fun x => x.testBit i)) := by
  induction ls generalizing acc <;> simp [Nat.testBit_or,Bool.or_assoc, *]

theorem level_list_flags_exact (ls : List Level) (m : Bool) :
    (listBitsOf ls).testBit (if m then 1 else 0)=ls.any (fun l => hasLevel l m) := by
  simp [listBitsOf,fold_or_bit,Function.comp_def,level_flags_exact]

inductive RawLevel where
  | zero
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (n : Nat)
  | mvar (n : Nat)
deriving DecidableEq, Repr

structure LevelRow where
  tree : Level
  flags : Nat
deriving DecidableEq

def LevelRow.Valid (r : LevelRow) : Prop := r.flags=bitsOf r.tree

def RawLevel.earlier (r : RawLevel) (id : Nat) : Bool :=
  match r with
  | .succ a => decide (a<id)
  | .max a b | .imax a b => decide (a<id ∧ b<id)
  | _ => true

/-- All six actual parsed LevelNode::build flag branches. Actual row lookup
is logical checked sparse table access; actual native pointer and hash
payload correspondence remain explicit outside this model. -/
def assembleLevel (st : SparseTable LevelRow) : RawLevel→Option LevelRow
  | .zero => do pure ⟨.zero,← executeFlag zeroConstTemplate ExactLevelFlags.zeroConstRust 0 0⟩
  | .succ a => do
    let x ← TableLookup st a
    pure ⟨.succ x.tree,← executeFlag succTemplate ExactLevelFlags.succRust x.flags 0⟩
  | .max a b => do
    let x ← TableLookup st a
    let y ← TableLookup st b
    pure ⟨.max x.tree y.tree,← executeFlag maxTemplate ExactLevelFlags.maxRust x.flags y.flags⟩
  | .imax a b => do
    let x ← TableLookup st a
    let y ← TableLookup st b
    pure ⟨.imax x.tree y.tree,← executeFlag imaxTemplate ExactLevelFlags.imaxRust x.flags y.flags⟩
  | .param n => do pure ⟨.param n,← executeFlag paramTemplate ExactLevelFlags.paramRust 0 0⟩
  | .mvar n => do pure ⟨.mvar n,← executeFlag mvarTemplate ExactLevelFlags.mvarRust 0 0⟩

theorem assembled_level_valid (st : SparseTable LevelRow) (inv : TableValid LevelRow.Valid st)
    (r : RawLevel) (row : LevelRow) (h : assembleLevel st r=some row) : row.Valid := by
  cases r <;> simp [assembleLevel,level_zero_source,level_succ_source,level_max_source,level_imax_source,
    level_param_source,level_mvar_source,Option.bind_eq_some_iff] at h
  all_goals try (subst row; rfl)
  case succ a =>
    obtain ⟨x,hx,he⟩ := h
    subst row
    exact table_lookup_valid st _ inv a x hx
  case max a b =>
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst row
    have hx' := table_lookup_valid st _ inv a x hx
    have hy' := table_lookup_valid st _ inv b y hy
    simp [LevelRow.Valid,bitsOf] at hx' hy' ⊢
    rw [hx',hy']
  case imax a b =>
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst row
    have hx' := table_lookup_valid st _ inv a x hx
    have hy' := table_lookup_valid st _ inv b y hy
    simp [LevelRow.Valid,bitsOf] at hx' hy' ⊢
    rw [hx',hy']

def publishLevel (st : SparseTable LevelRow) (id : Nat) (r : RawLevel) : Option (SparseTable LevelRow) := do
  if r.earlier id then
    let row ← assembleLevel st r
    fill st id row
  else none

theorem publish_level_preserves (st next : SparseTable LevelRow) (inv : TableValid LevelRow.Valid st)
    (id : Nat) (r : RawLevel) (h : publishLevel st id r=some next) :
    TableValid LevelRow.Valid next := by
  unfold publishLevel at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨row,hr,hf⟩ := h
    exact fill_preserves st next id row _ inv (assembled_level_valid st inv r row hr) hf
  · cases h

def replayLevels (st : SparseTable LevelRow) : List (Nat×RawLevel)→Option (SparseTable LevelRow)
  | [] => some st
  | (id,r)::rs => do replayLevels (← publishLevel st id r) rs

theorem level_replay_preserves (st final : SparseTable LevelRow) (rs : List (Nat×RawLevel))
    (inv : TableValid LevelRow.Valid st) (h : replayLevels st rs=some final) :
    TableValid LevelRow.Valid final := by
  induction rs generalizing st with
  | nil => simp [replayLevels] at h; subst final; exact inv
  | cons hd tl ih =>
    rcases hd with ⟨id,r⟩
    simp [replayLevels,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,ht⟩ := h
    exact ih next (publish_level_preserves st next inv id r hn) ht

theorem empty_table_valid {α : Type} (p : α→Prop) (n : Nat) :
    TableValid p (List.replicate n none) := by
  intro r hr; have hh := List.eq_of_mem_replicate hr; cases hh

theorem level_replay_established (n : Nat) (final : SparseTable LevelRow) (rs : List (Nat×RawLevel))
    (h : replayLevels (List.replicate n none) rs=some final) :
    TableValid LevelRow.Valid final :=
  level_replay_preserves _ _ _ (empty_table_valid _ _) h

theorem published_level_flags (n : Nat) (final : SparseTable LevelRow) (rs : List (Nat×RawLevel))
    (h : replayLevels (List.replicate n none) rs=some final) (i : Nat) (r : LevelRow)
    (hr : TableLookup final i=some r) (m : Bool) :
    r.flags.testBit (if m then 1 else 0)=hasLevel r.tree m := by
  have hv := table_lookup_valid final _ (level_replay_established n final rs h) i r hr
  unfold LevelRow.Valid at hv
  rw [hv]
  exact level_flags_exact r.tree m

structure LevelListRow where
  trees : List Level
  flags : Nat
deriving DecidableEq

def LevelListRow.Valid (r : LevelListRow) : Prop := r.flags=listBitsOf r.trees

def resolveList (st : SparseTable LevelRow) : List Nat→Option (List LevelRow)
  | [] => some []
  | id::ids => do pure ((← TableLookup st id)::(← resolveList st ids))

theorem resolved_list_valid (st : SparseTable LevelRow) (inv : TableValid LevelRow.Valid st)
    (ids : List Nat) (rows : List LevelRow) (h : resolveList st ids=some rows) :
    ∀ r∈rows,r.Valid := by
  induction ids generalizing rows with
  | nil => simp [resolveList] at h; subst rows; simp
  | cons id ids ih =>
    simp [resolveList,Option.bind_eq_some_iff] at h
    obtain ⟨row,hr,rest,ht,he⟩ := h
    subst rows
    intro r hm
    simp at hm
    rcases hm with hm|hm
    · subst r; exact table_lookup_valid st _ inv id row hr
    · exact ih rest ht r hm

theorem valid_row_map (rows : List LevelRow) (h : ∀ r∈rows,r.Valid) :
    rows.map LevelRow.flags=(rows.map LevelRow.tree).map bitsOf := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp [LevelRow.Valid] at h
    simp [h.1,ih h.2]

def assembleList (st : SparseTable LevelRow) (ids : List Nat) : Option LevelListRow := do
  let rows ← resolveList st ids
  let flags ← executeListFlags (rows.map LevelRow.flags)
  some ⟨rows.map LevelRow.tree,flags⟩

theorem assembled_list_valid (st : SparseTable LevelRow) (inv : TableValid LevelRow.Valid st)
    (ids : List Nat) (row : LevelListRow) (h : assembleList st ids=some row) :
    row.Valid := by
  unfold assembleList at h
  simp [Option.bind_eq_some_iff,list_flags_source] at h
  obtain ⟨rows,hr,he⟩ := h
  subst row
  unfold LevelListRow.Valid listBitsOf
  rw [valid_row_map rows (resolved_list_valid st inv ids rows hr)]

def publishList (levels : SparseTable LevelRow) (lists : SparseTable LevelListRow)
    (id : Nat) (ids : List Nat) : Option (SparseTable LevelListRow) := do
  let row ← assembleList levels ids
  fill lists id row

theorem publish_list_preserves (levels : SparseTable LevelRow) (lists next : SparseTable LevelListRow)
    (lv : TableValid LevelRow.Valid levels) (li : TableValid LevelListRow.Valid lists)
    (id : Nat) (ids : List Nat) (h : publishList levels lists id ids=some next) :
    TableValid LevelListRow.Valid next := by
  unfold publishList at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨row,hr,hf⟩ := h
  exact fill_preserves lists next id row _ li (assembled_list_valid levels lv ids row hr) hf

structure Tables where
  levels : SparseTable LevelRow
  lists : SparseTable LevelListRow

def Tables.Valid (st : Tables) : Prop :=
  TableValid LevelRow.Valid st.levels ∧ TableValid LevelListRow.Valid st.lists

inductive Step where
  | level (id : Nat) (r : RawLevel)
  | list (id : Nat) (ids : List Nat)

def step (st : Tables) : Step→Option Tables
  | .level id r => do pure {st with levels:=← publishLevel st.levels id r}
  | .list id ids => do pure {st with lists:=← publishList st.levels st.lists id ids}

theorem step_preserves (st next : Tables) (inv : st.Valid) (s : Step) (h : step st s=some next) :
    next.Valid := by
  cases s <;> simp [step,Option.bind_eq_some_iff] at h
  case level id r =>
    obtain ⟨lev,hl,he⟩ := h
    subst next
    exact ⟨publish_level_preserves _ _ inv.1 id r hl,inv.2⟩
  case list id ids =>
    obtain ⟨ls,hl,he⟩ := h
    subst next
    exact ⟨inv.1,publish_list_preserves _ _ _ inv.1 inv.2 id ids hl⟩

def replay (st : Tables) : List Step→Option Tables
  | [] => some st
  | s::ss => do replay (← step st s) ss

theorem replay_preserves (st final : Tables) (inv : st.Valid) (ss : List Step)
    (h : replay st ss=some final) : final.Valid := by
  induction ss generalizing st with
  | nil => simp [replay] at h;subst final;exact inv
  | cons s ss ih =>
    simp [replay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,hr⟩ := h
    exact ih next (step_preserves st next inv s hn) hr

def allHoles (n m : Nat) : Tables := ⟨List.replicate n none,List.replicate m none⟩

theorem tables_established (n m : Nat) (final : Tables) (ss : List Step)
    (h : replay (allHoles n m) ss=some final) : final.Valid :=
  replay_preserves _ _ ⟨empty_table_valid _ _,empty_table_valid _ _⟩ ss h

theorem published_level_list_flags (n m : Nat) (final : Tables) (ss : List Step)
    (h : replay (allHoles n m) ss=some final) (i : Nat) (r : LevelListRow)
    (hr : TableLookup final.lists i=some r) (isMeta : Bool) :
    r.flags.testBit (if isMeta then 1 else 0)=r.trees.any (fun l => hasLevel l isMeta) := by
  have hv := table_lookup_valid final.lists _ (tables_established n m final ss h).2 i r hr
  unfold LevelListRow.Valid at hv
  rw [hv]
  exact level_list_flags_exact r.trees isMeta

#print axioms level_flags_exact
#print axioms level_list_flags_exact
#print axioms assembled_level_valid
#print axioms level_replay_established
#print axioms published_level_flags
#print axioms assembled_list_valid
#print axioms publish_list_preserves
#print axioms tables_established
#print axioms published_level_list_flags
end RustLevelFlags
