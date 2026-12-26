import Cache
namespace RustScope
open KernelLevels RustLevelFlags SleanMetadata

theorem fill_live {α : Type} (old new : SparseTable α) (i : Nat) (r : α)
    (h : fill old i r=some new) (j : Nat) (x : α) (hx : TableLookup old j=some x) :
    TableLookup new j=some x := by
  by_cases eq : j=i
  · subst j
    have hh := (fill_lookup_new old new i r h).2
    simp [TableLookup,hh] at hx
  · rw [fill_lookup_same old new i r h j eq]
    exact hx

theorem publish_level_live (old new : SparseTable LevelRow) (i : Nat) (r : RawLevel)
    (h : publishLevel old i r=some new) (j : Nat) (x : LevelRow) (hx : TableLookup old j=some x) :
    TableLookup new j=some x := by
  unfold publishLevel at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨row,hr,hf⟩ := h
    exact fill_live _ _ _ _ hf j x hx
  · cases h

theorem publish_list_live (levels : SparseTable LevelRow) (old new : SparseTable LevelListRow)
    (i : Nat) (ids : List Nat) (h : publishList levels old i ids=some new)
    (j : Nat) (x : LevelListRow) (hx : TableLookup old j=some x) :
    TableLookup new j=some x := by
  unfold publishList at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨row,hr,hf⟩ := h
  exact fill_live _ _ _ _ hf j x hx

theorem readKey_exact_extend (old new : Db)
    (hl : ∀ i r, TableLookup old.levels i=some r→TableLookup new.levels i=some r)
    (hs : ∀ i r, TableLookup old.lists i=some r→TableLookup new.lists i=some r) :
    Extends old new := by
  intro key value h
  unfold readKey at h ⊢
  cases hls : TableLookup old.lists key.1 with
  | none => rw [hls] at h; cases h
  | some ls =>
    rw [hls] at h
    rw [hs _ _ hls]
    cases hps : paramNames ls.trees with
    | none => simp [hps] at h
    | some ps =>
      cases hr : TableLookup old.levels key.2 with
      | none => simp [hr] at h
      | some row =>
        rw [hl _ _ hr]
        simpa [hps,hr] using h

def Db.valid (db : Db) : Prop :=
  TableValid LevelRow.Valid db.levels ∧ TableValid LevelListRow.Valid db.lists

def publish (db : Db) : RustLevelFlags.Step→Option Db
  | .level id raw => do pure {db with levels:=← publishLevel db.levels id raw}
  | .list id ids => do pure {db with lists:=← publishList db.levels db.lists id ids}

theorem publish_sound (db next : Db) (s : RustLevelFlags.Step) (v : db.valid) (h : publish db s=some next) :
    next.valid ∧ Extends db next := by
  cases s <;> simp [publish,Option.bind_eq_some_iff] at h
  case level id raw =>
    obtain ⟨new,hn,he⟩ := h
    subst next
    exact ⟨⟨publish_level_preserves _ _ v.1 _ _ hn,v.2⟩,
      readKey_exact_extend _ _ (publish_level_live _ _ _ _ hn) (fun _ _ h=>h)⟩
  case list id ids =>
    obtain ⟨new,hn,he⟩ := h
    subst next
    exact ⟨⟨v.1,publish_list_preserves _ _ _ v.1 v.2 _ _ hn⟩,
      readKey_exact_extend _ _ (fun _ _ h=>h) (publish_list_live _ _ _ _ _ hn)⟩

structure Session where
  db : Db
  memo : Memo

def Session.valid (s : Session) : Prop := s.db.valid ∧ MemoValid s.db s.memo

def fresh (nl np : Nat) : Session := ⟨⟨List.replicate nl none,List.replicate np none⟩,emptyMemo⟩

theorem fresh_valid (nl np : Nat) : (fresh nl np).valid := by
  exact ⟨⟨empty_table_valid _ _,empty_table_valid _ _⟩,empty_valid _⟩

inductive Op where
  | publish (s : RustLevelFlags.Step)
  | check (key : Key)
  | reset (nl np : Nat)
  | clearMemo

def operate (s : Session) : Op→Option Session
  | .publish p => do pure {s with db:=← publish s.db p}
  | .check key => do pure {s with memo:=← checkLevel s.db s.memo false key}
  | .reset nl np => some (fresh nl np)
  | .clearMemo => some {s with memo:=emptyMemo}

theorem operate_preserves (s next : Session) (op : Op) (v : s.valid) (h : operate s op=some next) :
    next.valid ∧ (∀ k, op=.check k→Scoped s.db k) := by
  cases op <;> simp [operate,Option.bind_eq_some_iff] at h
  case publish p =>
    obtain ⟨db,hd,he⟩ := h
    subst next
    have hv := publish_sound _ _ _ v.1 hd
    exact ⟨⟨hv.1,extend_memo_valid _ _ _ hv.2 v.2⟩,by intro k hk;cases hk⟩
  case check k =>
    obtain ⟨memo,hm,he⟩ := h
    subst next
    have hv := check_sound _ _ _ _ v.1.1 v.2 hm
    exact ⟨⟨v.1,hv.2⟩,by intro j hj;cases hj;exact hv.1⟩
  case reset nl np =>
    subst next
    exact ⟨fresh_valid _ _,by intro k hk;cases hk⟩
  case clearMemo =>
    subst next
    exact ⟨⟨v.1,empty_valid _⟩,by intro k hk;cases hk⟩

/-- Semantic invariant established from genuinely empty tables and cache,
preserved through arbitrary successful interleaving of logical publication,
declaration-mode checks, and complete reset. -/
inductive Reach : Session→Prop where
  | start (nl np : Nat) : Reach (fresh nl np)
  | next {s t : Session} (h : Reach s) (op : Op) (hs : operate s op=some t) : Reach t

theorem reach_valid {s : Session} (h : Reach s) : s.valid := by
  induction h
  case start => exact fresh_valid _ _
  case next h op hs ih => exact (operate_preserves _ _ _ ih hs).1

theorem reachable_check_sound (s next : Session) (k : Key) (r : Reach s)
    (h : operate s (.check k)=some next) : Scoped s.db k ∧ Reach next :=
  ⟨(operate_preserves _ _ _ (reach_valid r) h).2 k rfl,.next r _ h⟩

#print axioms fill_live
#print axioms publish_level_live
#print axioms publish_list_live
#print axioms readKey_exact_extend
#print axioms publish_sound
#print axioms fresh_valid
#print axioms operate_preserves
#print axioms reach_valid
#print axioms reachable_check_sound
end RustScope
