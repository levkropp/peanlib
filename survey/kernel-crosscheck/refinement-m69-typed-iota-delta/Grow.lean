import MapState
namespace RustMemo
open RustApp
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
/-- Rehashing uses the stored full hash and relocates exact old entries.
While growing tracking is false and the logical len stays unchanged. -/
def moveEntry {K V : Type} [DecidableEq K] (s : MapState K V) (e : Entry K V) :
    Option (MapState K V) := do
  let i ← targetLoop s.bits s.table e.hash e.key false (cap s.bits) (home s.bits e.hash)
  some {s with table:=writeSlot s.table i (some e)}

theorem move_entry_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s next : MapState K V) (e : Entry K V)
    (v : MapValid hash judg s) (track : s.tracked=false) (len : s.len>0)
    (ke : e.hash=hash e.key ∧ e.hash≠0 ∧ judg e.key e.value)
    (h : moveEntry s e=some next) :
    MapValid hash judg next ∧ next.tracked=false ∧ next.len=s.len ∧ next.bits=s.bits := by
  unfold moveEntry at h
  change ((targetLoop s.bits s.table e.hash e.key false (cap s.bits) (home s.bits e.hash)).bind
    fun i=>some {s with table:=writeSlot s.table i (some e)})=some next at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨i,hi,hnext⟩ := h
  cases hnext
  have bound := (target_loop_sound _ _ _ _ _ _ _ _ (home_bound _ _) hi).1
  refine ⟨⟨slot_write_valid _ _ _ _ _ _ v.1 bound ke,v.2.1,?_⟩,track,rfl,rfl⟩
  intro j f hf
  exact ⟨by simp [track],len⟩

def growWalk {K V : Type} [DecidableEq K] (old : Slots K V) :
    List Nat→MapState K V→Option (MapState K V)
  | [],s=>some s
  | i::is,s=>match old i with
    | none=>growWalk old is s
    | some e=>do
      let next ← moveEntry s e
      growWalk old is next

theorem grow_walk_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (old : Slots K V) (is : List Nat) (s next : MapState K V)
    (v : MapValid hash judg s) (track : s.tracked=false)
    (oldValid : ∀ i e,old i=some e→e.hash=hash e.key ∧ e.hash≠0 ∧ judg e.key e.value)
    (oldNonempty : ∀ i e,old i=some e→s.len>0)
    (h : growWalk old is s=some next) :
    MapValid hash judg next ∧ next.tracked=false ∧ next.len=s.len ∧ next.bits=s.bits := by
  induction is generalizing s with
  | nil => cases h;exact ⟨v,track,rfl,rfl⟩
  | cons i is ih =>
    simp only [growWalk] at h
    cases he : old i with
    | none => rw [he] at h;exact ih _ v track oldNonempty h
    | some e =>
      rw [he] at h
      change ((moveEntry s e).bind fun z=>growWalk old is z)=some next at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨mid,hm,hrest⟩ := h
      obtain ⟨vm,tm,lm,bm⟩ := move_entry_valid _ _ _ _ _ v track (oldNonempty _ _ he) (oldValid _ _ he) hm
      have nh : ∀ i e,old i=some e→mid.len>0 := by rw [lm];exact oldNonempty
      obtain ⟨vn,tn,ln,bn⟩ := ih _ vm tm nh hrest
      exact ⟨vn,tn,ln.trans lm,bn.trans bm⟩

def growingStart {K V : Type} (s : MapState K V) : MapState K V :=
  ⟨s.bits+1,emptySlots _,s.len,false,[]⟩
def sourceGrow {K V : Type} [DecidableEq K] (s : MapState K V) : Option (MapState K V) :=
  if parseApp ExactMap.growRust MapGrammar.growRust then growWalk s.table (List.range (cap s.bits)) (growingStart s)
  else none

theorem source_grow_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s next : MapState K V) (v : MapValid hash judg s) (h : sourceGrow s=some next) :
    MapValid hash judg next ∧ next.tracked=false ∧ next.len=s.len ∧ next.bits=s.bits+1 := by
  simp only [sourceGrow,source_grow,↓reduceIte] at h
  have start : MapValid hash judg (growingStart s) := by
    refine ⟨?_,⟨by simp [growingStart],?_⟩⟩
    · intro i e h;cases h
    · intro i e h;cases h
  exact grow_walk_valid _ _ _ _ _ _ start rfl (fun i e he=>(v.1 _ _ he).2) (fun i e he=>(v.2.2 _ _ he).2) h

/-- Native insertion grows or clears on threshold; only after that does it
perform the source probe insertion. A finite fuel exhaustion fails closed. -/
def sourceInsert {K V : Type} [DecidableEq K] (hash : K→UInt32) (most : Nat)
    (s : MapState K V) (k : K) (value : V) : Option (MapState K V) := do
  let base ← if (s.len+1)*2>cap s.bits then
    if cap s.bits≥most then some (MapState.empty K V s.bits) else sourceGrow s
    else some s
  sourceInsertNoGrow hash base k value

theorem source_insert_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (most : Nat) (s next : MapState K V) (k : K) (value : V)
    (v : MapValid hash judg s) (kv : judg k value)
    (h : sourceInsert hash most s k value=some next) : MapValid hash judg next := by
  unfold sourceInsert at h
  split at h
  · split at h
    · change sourceInsertNoGrow hash (MapState.empty K V s.bits) k value=some next at h
      exact insert_no_grow_valid _ _ _ _ _ _ (map_empty_valid _ _ _) kv h
    · change ((sourceGrow s).bind fun base=>sourceInsertNoGrow hash base k value)=some next at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨base,hb,hi⟩ := h
      exact insert_no_grow_valid _ _ _ _ _ _ (source_grow_valid _ _ _ _ v hb).1 kv hi
  · change sourceInsertNoGrow hash s k value=some next at h
    exact insert_no_grow_valid _ _ _ _ _ _ v kv h

/-- Successful lookup implies the entry's semantic judgment from exact
live slot invariant, independent of collisions/hash-injectivity. -/
theorem map_get_sound {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s : MapState K V) (k : K) (value : V) (v : MapValid hash judg s)
    (h : sourceGet s.bits s.table hash k=some value) : judg k value := by
  obtain ⟨i,e,he,_,hk,hv⟩ := source_get_sound _ _ _ _ _ h
  exact hk ▸ hv ▸ (v.1 _ _ he).2.2.2

#print axioms move_entry_valid
#print axioms grow_walk_valid
#print axioms source_grow_valid
#print axioms source_insert_valid
#print axioms map_get_sound
end RustMemo
