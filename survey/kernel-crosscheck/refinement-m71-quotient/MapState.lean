import Probe
namespace RustMemo
open RustApp
set_option maxHeartbeats 8000000
structure MapState (K V : Type) where
  bits : Nat
  table : Slots K V
  len : Nat
  tracked : Bool
  filled : List Nat

def trackable (bits : Nat) : Bool := decide (cap bits≤2^32)
def MapState.empty (K V : Type) (bits : Nat) : MapState K V :=
  ⟨bits,emptySlots _,0,trackable bits,[]⟩

def SlotValid {K V : Type} (hash : K→UInt32) (judg : K→V→Prop)
    (bits : Nat) (t : Slots K V) : Prop :=
  ∀ i e,t i=some e→i<cap bits ∧ e.hash=hash e.key ∧ e.hash≠0 ∧ judg e.key e.value

def DirtyValidMap {K V : Type} (s : MapState K V) : Prop :=
  (∀ i∈s.filled,i<cap s.bits) ∧
  (∀ i e,s.table i=some e→(s.tracked=true→i∈s.filled) ∧ s.len>0)

def MapValid {K V : Type} (hash : K→UInt32) (judg : K→V→Prop) (s : MapState K V) : Prop :=
  SlotValid hash judg s.bits s.table ∧ DirtyValidMap s

theorem map_empty_valid {K V : Type} (hash : K→UInt32) (judg : K→V→Prop) (bits : Nat) :
    MapValid hash judg (MapState.empty K V bits) := by
  refine ⟨?_,⟨by simp [MapState.empty],?_⟩⟩
  · intro i e h;cases h
  · intro i e h;cases h

/-- Actual note_filled records at most one eighth of the table, then exits
tracking mode. This is independent of the separate direct-cache threshold. -/
def note {K V : Type} (s : MapState K V) (i : Nat) : MapState K V :=
  if s.tracked then
    if s.filled.length<cap s.bits/8 then {s with filled:=s.filled++[i]}
    else {s with tracked:=false}
  else s

theorem note_old {K V : Type} (s : MapState K V) (i j : Nat)
    (h : s.tracked=true→j∈s.filled) : (note s i).tracked=true→j∈(note s i).filled := by
  unfold note
  split
  · rename_i hs
    split
    · intro _;simp [h hs]
    · simp
  · exact h

theorem note_new {K V : Type} (s : MapState K V) (i : Nat) :
    (note s i).tracked=true→i∈(note s i).filled := by
  unfold note
  split
  · split <;> simp
  · rename_i h
    exact fun q=>False.elim (h q)

theorem note_bounds {K V : Type} (s : MapState K V) (i : Nat)
    (hold : ∀ j∈s.filled,j<cap s.bits) (hi : i<cap s.bits) :
    ∀ j∈(note s i).filled,j<cap s.bits := by
  unfold note
  split
  · split
    · intro j h; simp at h
      rcases h with h|rfl
      · exact hold _ h
      · exact hi
    · exact hold
  · exact hold

theorem note_unchanged {K V : Type} (s : MapState K V) (i : Nat) :
    (note s i).bits=s.bits ∧ (note s i).table=s.table ∧ (note s i).len=s.len := by
  unfold note
  split
  · split <;> simp
  · simp

def putSlot {K V : Type} (s : MapState K V) (i : Nat) (e : Entry K V) : MapState K V :=
  match s.table i with
  | none=>note {s with table:=writeSlot s.table i (some e),len:=s.len+1} i
  | some _=>{s with table:=writeSlot s.table i (some e)}

theorem slot_write_valid {K V : Type} (hash : K→UInt32) (judg : K→V→Prop)
    (bits : Nat) (t : Slots K V) (i : Nat) (e : Entry K V)
    (v : SlotValid hash judg bits t) (hi : i<cap bits) (he : e.hash=hash e.key ∧ e.hash≠0 ∧ judg e.key e.value) :
    SlotValid hash judg bits (writeSlot t i (some e)) := by
  intro j f hf
  unfold writeSlot at hf
  split at hf
  · rename_i hj;subst j;cases hf;exact ⟨hi,he⟩
  · exact v _ _ hf

theorem put_slot_valid {K V : Type} (hash : K→UInt32) (judg : K→V→Prop)
    (s : MapState K V) (i : Nat) (e : Entry K V)
    (v : MapValid hash judg s) (hi : i<cap s.bits) (he : e.hash=hash e.key ∧ e.hash≠0 ∧ judg e.key e.value) :
    MapValid hash judg (putSlot s i e) := by
  have wt := slot_write_valid hash judg s.bits s.table i e v.1 hi he
  cases hr : s.table i with
  | none =>
    unfold putSlot
    rw [hr]
    let t : MapState K V := {s with table:=writeSlot s.table i (some e),len:=s.len+1}
    change MapValid hash judg (note t i)
    obtain ⟨hb,ht,hl⟩ := note_unchanged t i
    refine ⟨?_,?_,?_⟩
    · rw [hb,ht];exact wt
    · rw [hb];exact note_bounds t i v.2.1 hi
    · intro j f hf
      rw [ht] at hf
      refine ⟨?_,by rw [hl];change 0<s.len+1;omega⟩
      unfold t at hf
      simp only at hf
      unfold writeSlot at hf
      split at hf
      · rename_i hji
        subst j
        exact note_new t i
      · exact note_old t i j (v.2.2 _ _ hf).1
  | some old =>
    unfold putSlot
    rw [hr]
    refine ⟨wt,v.2.1,?_⟩
    intro j f hf
    change writeSlot s.table i (some e) j=some f at hf
    unfold writeSlot at hf
    split at hf
    · rename_i hji;subst j;exact v.2.2 _ _ hr
    · exact v.2.2 _ _ hf

def sourceInsertNoGrow {K V : Type} [DecidableEq K] (hash : K→UInt32) (s : MapState K V) (k : K) (v : V) :
    Option (MapState K V) := do
  if parseApp ExactMap.insertRust MapGrammar.insertRust && parseApp ExactMap.noteRust MapGrammar.noteRust then
    if hash k=0 then none else
    let i ← targetLoop s.bits s.table (hash k) k true (cap s.bits) (home s.bits (hash k))
    some (putSlot s i ⟨hash k,k,v⟩)
  else none

theorem insert_no_grow_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s next : MapState K V) (k : K) (value : V)
    (v : MapValid hash judg s) (hJ : judg k value)
    (h : sourceInsertNoGrow hash s k value=some next) : MapValid hash judg next := by
  unfold sourceInsertNoGrow at h
  rw [source_insert,source_note] at h
  simp only [Bool.and_self,↓reduceIte] at h
  split at h
  · cases h
  · rename_i hn
    change ((targetLoop s.bits s.table (hash k) k true (cap s.bits) (home s.bits (hash k))).bind
      fun i=>some (putSlot s i ⟨hash k,k,value⟩))=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨i,hi,hnext⟩ := h
    cases hnext
    have ib := (target_loop_sound _ _ _ _ _ _ _ _ (home_bound _ _) hi).1
    exact put_slot_valid _ _ _ _ _ v ib ⟨rfl,hn,hJ⟩

/-- Source clear either uses the complete tracked list or wipes all slots.
The tracked-list invariant guarantees no stale entry survives. -/
def clearTable {K V : Type} (s : MapState K V) : Slots K V :=
  if s.tracked then clearSlots s.table s.filled else emptySlots _

theorem clear_table_exact {K V : Type} (s : MapState K V) (d : DirtyValidMap s) :
    clearTable s=emptySlots _ := by
  funext i
  unfold clearTable
  split
  · rename_i h
    by_cases hm : i∈s.filled
    · exact clear_slot_member _ _ _ hm
    · rw [clear_slot_unchanged _ _ _ hm]
      cases ht : s.table i with
      | none => rfl
      | some e => exact False.elim (hm ((d.2 _ _ ht).1 h))
  · rfl

def sourceReset {K V : Type} (s : MapState K V) (keepBits : Nat) : Option (MapState K V) :=
  if parseApp ExactMap.resetRust MapGrammar.resetRust && parseApp ExactMap.clearRust MapGrammar.clearRust then
    if cap s.bits>cap keepBits then some (MapState.empty K V keepBits)
    else if s.len>0 || !s.tracked then some ⟨s.bits,clearTable s,0,trackable s.bits,[]⟩
    else some {s with len:=0}
  else none

theorem reset_empty_table {K V : Type} (s next : MapState K V) (keepBits : Nat)
    (d : DirtyValidMap s) (h : sourceReset s keepBits=some next) :
    next.table=emptySlots _ := by
  simp only [sourceReset,source_reset,source_clear,Bool.and_self,↓reduceIte] at h
  split at h
  · cases h;rfl
  · split at h
    · cases h;exact clear_table_exact s d
    · rename_i hh
      cases h
      funext i
      cases ht : s.table i with
      | none => rfl
      | some e =>
        have hp := (d.2 _ _ ht).2
        simp [hp] at hh
#print axioms map_empty_valid
#print axioms note_old
#print axioms note_new
#print axioms note_bounds
#print axioms note_unchanged
#print axioms slot_write_valid
#print axioms put_slot_valid
#print axioms insert_no_grow_valid
#print axioms clear_table_exact
#print axioms reset_empty_table
end RustMemo
