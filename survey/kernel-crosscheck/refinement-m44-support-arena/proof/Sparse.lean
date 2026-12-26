import Arena
namespace SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

abbrev SparseTable (α : Type) := List (Option α)
def TableLookup {α : Type} (st : SparseTable α) (id : Nat) : Option α :=
  (st[id]?).join

/-- Publish in a previously reserved empty slot only. Existing entry,
out-of-range ID, and missing child each fail closed. -/
def fill {α : Type} : SparseTable α → Nat → α → Option (SparseTable α)
  | [], _, _ => none
  | none::rest, 0, x => some (some x::rest)
  | some _::_, 0, _ => none
  | c::rest, i+1, x => do pure (c::(← fill rest i x))

def TableValid {α : Type} (p : α→Prop) (st : SparseTable α) : Prop :=
  ∀ r : α, some r ∈ st → p r

theorem table_lookup_valid {α : Type} (st : SparseTable α) (p : α→Prop) (inv : TableValid p st)
    (i : Nat) (r : α) (h : TableLookup st i=some r) : p r := by
  unfold TableLookup at h
  cases he : st[i]? with
  | none => simp [he] at h
  | some c =>
    simp [he] at h
    subst c
    exact inv r (List.mem_of_getElem? he)

theorem fill_preserves {α : Type} (st next : SparseTable α) (i : Nat) (r : α) (p : α→Prop)
    (inv : TableValid p st) (valid : p r) (h : fill st i r=some next) : TableValid p next := by
  induction st generalizing next i with
  | nil => simp [fill] at h
  | cons c cs ih =>
    have hc : TableValid p cs := by intro y hy; exact inv y (List.mem_cons_of_mem _ hy)
    cases i with
    | zero =>
      cases c <;> simp [fill] at h
      subst next
      intro y hy
      simp at hy
      rcases hy with he|he
      · subst y; exact valid
      · exact hc y he
    | succ i =>
      simp [fill,Option.bind_eq_some_iff] at h
      obtain ⟨tail,ht,hn⟩ := h
      subst next
      intro y hy
      simp at hy
      rcases hy with he|he
      · exact inv y (by simp [he])
      · exact ih tail i hc ht y he

theorem fill_lookup_same {α : Type} (st next : SparseTable α) (i : Nat) (r : α)
    (h : fill st i r=some next) (j : Nat) (hj : j≠i) :
    TableLookup next j=TableLookup st j := by
  induction st generalizing next i j with
  | nil => simp [fill] at h
  | cons c cs ih =>
    cases i with
    | zero =>
      cases c <;> simp [fill] at h
      subst next
      cases j with
      | zero => exact False.elim (hj rfl)
      | succ j => rfl
    | succ i =>
      simp [fill,Option.bind_eq_some_iff] at h
      obtain ⟨tail,ht,hn⟩ := h
      subst next
      cases j with
      | zero => rfl
      | succ j => exact ih tail i ht j (by omega)

theorem fill_lookup_new {α : Type} (st next : SparseTable α) (i : Nat) (r : α)
    (h : fill st i r=some next) : TableLookup next i=some r ∧ st[i]?=some none := by
  induction st generalizing next i with
  | nil => simp [fill] at h
  | cons c cs ih =>
    cases i with
    | zero =>
      cases c <;> simp [fill] at h
      subst next; exact ⟨rfl,rfl⟩
    | succ i =>
      simp [fill,Option.bind_eq_some_iff] at h
      obtain ⟨tail,ht,hn⟩ := h
      subst next
      exact ih tail i ht

theorem fill_length {α : Type} (st next : SparseTable α) (i : Nat) (r : α)
    (h : fill st i r=some next) : next.length=st.length := by
  induction st generalizing next i with
  | nil => simp [fill] at h
  | cons c cs ih =>
    cases i with
    | zero =>
      cases c <;> simp [fill] at h
      subst next; rfl
    | succ i =>
      simp [fill,Option.bind_eq_some_iff] at h
      obtain ⟨tail,ht,hn⟩ := h
      subst next; simp [ih tail i ht]

def Raw.earlier (raw : Raw Nat) (id : Nat) : Bool :=
  match raw with
  | .app a b | .lam a b | .pi a b => decide (a<id && b<id)
  | .letE a b c => decide (a<id ∧ b<id ∧ c<id)
  | .mdata a | .proj a => decide (a<id)
  | _ => true

theorem earlier_sound (raw : Raw Nat) (id : Nat) (h : raw.earlier id=true) :
    raw.all (·<id) := by
  cases raw <;> simp [Raw.earlier,Raw.all] at h ⊢
  all_goals exact h

def publishSparse (st : SparseTable Row) (id : Nat) (raw : Raw Nat) : Option (SparseTable Row) := do
  if raw.earlier id then
    let resolved ← raw.mapM (TableLookup st)
    fill st id resolved.assemble
  else none

theorem sparse_preserves (st next : SparseTable Row) (id : Nat) (raw : Raw Nat)
    (inv : TableValid Row.Valid st) (h : publishSparse st id raw=some next) :
    TableValid Row.Valid next := by
  unfold publishSparse at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,hf⟩ := h
    have allValid := mapM_valid raw (TableLookup st) Row.Valid (table_lookup_valid st Row.Valid inv) r hr
    exact fill_preserves st next id r.assemble Row.Valid inv (assemble_valid _ allValid) hf
  · cases h

theorem sparse_old_readback (st next : SparseTable Row) (id : Nat) (raw : Raw Nat)
    (h : publishSparse st id raw=some next) (j : Nat) (hj : j≠id) :
    TableLookup next j=TableLookup st j := by
  unfold publishSparse at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨r,_,hf⟩ := h
    exact fill_lookup_same st next id r.assemble hf j hj
  · cases h

theorem sparse_fresh_slot (st next : SparseTable Row) (id : Nat) (raw : Raw Nat)
    (h : publishSparse st id raw=some next) :
    st[id]?=some none ∧ raw.all (·<id) ∧ ∃ r, TableLookup next id=some r := by
  unfold publishSparse at h
  split at h
  · rename_i he
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨r,_,hf⟩ := h
    have hh := fill_lookup_new st next id r.assemble hf
    exact ⟨hh.2,earlier_sound raw id he,r.assemble,hh.1⟩
  · cases h

def sparseReplay (st : SparseTable Row) : List (Nat×Raw Nat)→Option (SparseTable Row)
  | [] => some st
  | (id,raw)::rest => do sparseReplay (← publishSparse st id raw) rest

theorem sparse_replay_preserves (st final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (inv : TableValid Row.Valid st) (h : sparseReplay st steps=some final) :
    TableValid Row.Valid final := by
  induction steps generalizing st with
  | nil => simp [sparseReplay] at h; subst final; exact inv
  | cons hd tl ih =>
    rcases hd with ⟨id,raw⟩
    simp [sparseReplay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,ht⟩ := h
    exact ih next (sparse_preserves st next id raw inv hn) ht

theorem holes_valid (n : Nat) : TableValid Row.Valid (List.replicate n none) := by
  intro r hr; have h := List.eq_of_mem_replicate hr; cases h

theorem sparse_replay_established (n : Nat) (final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (h : sparseReplay (List.replicate n none) steps=some final) :
    TableValid Row.Valid final :=
  sparse_replay_preserves _ _ _ (holes_valid n) h

theorem sparse_replay_all_support (n : Nat) (final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (h : sparseReplay (List.replicate n none) steps=some final) (i : Nat) (r : Row)
    (hr : TableLookup final i=some r) (s : Nat) (hs : nativeSupportMask r.packed=some s) :
    ExactMask r.tree s := by
  have hv := table_lookup_valid final _ (sparse_replay_established n final steps h) i r hr
  unfold Row.Valid at hv
  rw [hv] at hs
  exact support_mask_exact r.tree _ hs

theorem sparse_replay_all_closed (n : Nat) (final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (h : sparseReplay (List.replicate n none) steps=some final) (i : Nat) (r : Row)
    (hr : TableLookup final i=some r) (hc : checkerClosed r.packed) :
    ScopedAt r.tree 0 ∧ contains r.tree .fvar=false ∧ contains r.tree .exprMVar=false ∧ contains r.tree .levelMVar=false := by
  have hv := table_lookup_valid final _ (sparse_replay_established n final steps h) i r hr
  unfold Row.Valid at hv
  rw [hv] at hc
  exact check_closed_sound r.tree hc

#print axioms fill_preserves
#print axioms fill_lookup_same
#print axioms fill_lookup_new
#print axioms sparse_fresh_slot
#print axioms sparse_replay_established
#print axioms sparse_replay_all_support
#print axioms sparse_replay_all_closed
end SleanMetadata
