import Scope
namespace RustScope
open KernelLevels RustLevelFlags SleanMetadata
set_option maxHeartbeats 8000000

abbrev Key := Nat × Nat
abbrev Memo := Nat → Option Key
def emptyMemo : Memo := fun _ => none

/-- Native direct mapped cache index. Hash collisions do not justify acceptance;
successful hits compare the full pair. Runtime casts are modeled on 64 bit target. -/
def mix (x y : UInt64) : UInt64 :=
  let m := (x ^^^ 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  let r := (m ^^^ y) * 0x94d049bb133111eb
  r ^^^ (r >>> 29)

def slot (k : Key) : Nat := (mix k.1.toUInt64 k.2.toUInt64).toNat &&& 1023

theorem slot_bound (k : Key) : slot k<1024 := by
  unfold slot
  exact Nat.and_lt_two_pow _ (n:=10) (by decide)

def write (c : Memo) (k : Key) : Memo := fun i => if i=slot k then some k else c i

structure Db where
  levels : SparseTable LevelRow
  lists : SparseTable LevelListRow

def readKey (db : Db) (k : Key) : Option (List Nat × LevelRow) := do
  let ls ← TableLookup db.lists k.1
  let ps ← paramNames ls.trees
  let row ← TableLookup db.levels k.2
  pure (ps,row)

def Scoped (db : Db) (k : Key) : Prop :=
  ∃ ps row, readKey db k=some (ps,row) ∧ ∀ n∈params row.tree,n∈ps

def MemoValid (db : Db) (m : Memo) : Prop := ∀ i k, m i=some k→Scoped db k

theorem empty_valid (db : Db) : MemoValid db emptyMemo := by
  intro i k h
  cases h

theorem write_preserves (db : Db) (m : Memo) (k : Key) (hm : MemoValid db m)
    (hk : Scoped db k) : MemoValid db (write m k) := by
  intro i j h
  unfold write at h
  split at h
  · cases h; exact hk
  · exact hm i j h

def liveKey (k : Key) : Bool := decide (k.1<4294967295 ∧ k.2<4294967295)

def checkLevel (db : Db) (m : Memo) (query : Bool) (k : Key) : Option Memo := do
  let .checkLevel ← parse .checkLevel ExactScope.checkRust | none
  if !(liveKey k) then none else
  let (ps,row) ← readKey db k
  if !(row.flags.testBit 0) || query then some m
  else if m (slot k)=some k then some m
  else if sourceUndef ps row.tree≠none then none
  else some (write m k)

/-- Every accepted declaration-mode check is genuinely scoped, including a
full-key hit. No hash injectivity or assumed correctness of cache contents. -/
theorem check_sound (db : Db) (m next : Memo) (k : Key)
    (v : TableValid LevelRow.Valid db.levels) (hm : MemoValid db m)
    (h : checkLevel db m false k=some next) :
    Scoped db k ∧ MemoValid db next := by
  simp only [checkLevel,source_check] at h
  change (if (!liveKey k)=true then none else
    (readKey db k).bind fun pr =>
      if (!pr.2.flags.testBit 0 || false)=true then some m
      else if m (slot k)=some k then some m
      else if sourceUndef pr.1 pr.2.tree≠none then none else some (write m k))=some next at h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨ps,row⟩,hr,hh⟩ := h
    have rvalid : row.Valid := by
      unfold readKey at hr
      cases hls : TableLookup db.lists k.1 with
      | none => rw [hls] at hr; cases hr
      | some ls =>
        rw [hls] at hr
        change ((paramNames ls.trees).bind fun ns => (TableLookup db.levels k.2).bind fun r => some (ns,r))=some (ps,row) at hr
        rw [Option.bind_eq_some_iff] at hr
        obtain ⟨ns,hn,hmapped⟩ := hr
        cases hrow : TableLookup db.levels k.2 with
        | none => rw [hrow] at hmapped; cases hmapped
        | some r =>
          rw [hrow] at hmapped
          have heq : (ns,r)=(ps,row) := Option.some.inj hmapped
          have hh : r=row := congrArg Prod.snd heq
          rw [←hh]
          exact table_lookup_valid _ _ v _ _ hrow
    split at hh
    · cases hh
      rename_i hs
      have hb : row.flags.testBit 0=false := by simpa using hs
      have hp : hasParam row.tree=false := by
        rw [←param_flag_eq,←level_flags_exact row.tree false,←rvalid]
        exact hb
      have hn : sourceUndef ps row.tree=none := by
        rw [source_undef_eq]
        rw [undefParam.eq_def]
        simp [hp]
      exact ⟨⟨ps,row,hr,(undefParam_none _ _).mp (by simpa [source_undef_eq] using hn)⟩,hm⟩
    · split at hh
      · cases hh
        exact ⟨hm _ _ (by assumption),hm⟩
      · split at hh
        · cases hh
        · cases hh
          rename_i hn
          have hh' : undefParam ps row.tree=none := by
            simpa [source_undef_eq] using hn
          have hk : Scoped db k := ⟨ps,row,hr,(undefParam_none _ _).mp hh'⟩
          exact ⟨hk,write_preserves _ _ _ hm hk⟩

/-- A cache survives append-only logical publication exactly when all old
key readbacks are preserved. On ID recycling native reset drops every entry.
No physical pointer or runtime equality is asserted by this model. -/
def Extends (old new : Db) : Prop :=
  ∀ key value, readKey old key=some value→readKey new key=some value

theorem extend_memo_valid (old new : Db) (m : Memo) (he : Extends old new)
    (hm : MemoValid old m) : MemoValid new m := by
  intro i k hi
  obtain ⟨ps,row,hr,hs⟩ := hm i k hi
  exact ⟨ps,row,he k (ps,row) hr,hs⟩

def perform (db : Db) (m : Memo) : List Key→Option Memo
  | [] => some m
  | key::keys => do perform db (← checkLevel db m false key) keys

theorem perform_preserves (db : Db) (m final : Memo) (ks : List Key) (v : TableValid LevelRow.Valid db.levels)
    (hm : MemoValid db m) (h : perform db m ks=some final) :
    MemoValid db final ∧ ∀ k∈ks, Scoped db k := by
  induction ks generalizing m with
  | nil => simp [perform] at h; subst final; simp [hm]
  | cons k ks ih =>
    simp [perform,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,ht⟩ := h
    obtain ⟨hk,hv⟩ := check_sound db m next k v hm hn
    obtain ⟨hf,hs⟩ := ih next hv ht
    refine ⟨hf,?_⟩
    intro j hj
    simp at hj
    rcases hj with rfl|hj
    · exact hk
    · exact hs j hj

theorem accepted_scope_sequence (db : Db) (final : Memo) (ks : List Key)
    (v : TableValid LevelRow.Valid db.levels) (h : perform db emptyMemo ks=some final) :
    MemoValid db final ∧ ∀ k∈ks,Scoped db k :=
  perform_preserves db emptyMemo final ks v (empty_valid db) h

#print axioms slot_bound
#print axioms empty_valid
#print axioms write_preserves
#print axioms check_sound
#print axioms extend_memo_valid
#print axioms perform_preserves
#print axioms accepted_scope_sequence
end RustScope
