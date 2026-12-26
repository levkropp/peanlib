import Dirty
import Application
namespace RustApp
open RustScope Lean4Lean
set_option maxHeartbeats 8000000
def instSlot (k : Key) : Nat := (mix k.1.toUInt64 k.2.toUInt64).toNat &&& 8191
theorem inst_slot_bound (k : Key) : instSlot k<8192 :=
  Nat.and_lt_two_pow _ (n:=13) (by decide)
structure InstDb where
  body : Nat→Option VExpr
  arg : Nat→Option VExpr
def instExpected (db : InstDb) (k : Key) : Option VExpr := do
  let body ← db.body k.1
  let arg ← db.arg k.2
  pure (body.inst arg)
structure InstEntry where
  key : Key
  out : VExpr
structure InstState where
  table : SlotCache InstEntry
  dirty : DirtyState
def InstState.empty : InstState := ⟨emptySlots _,DirtyState.empty⟩
def InstValid (db : InstDb) (s : InstState) : Prop :=
  DirtyValid 8192 s.dirty s.table ∧
  ∀ i e,s.table i=some e→instExpected db e.key=some e.out
theorem inst_empty_valid (db : InstDb) : InstValid db InstState.empty :=
  ⟨dirty_empty_valid _ _,by intro i e h;cases h⟩
def instWrite (s : InstState) (k : Key) (out : VExpr) : InstState :=
  ⟨writeSlot s.table (instSlot k) (some ⟨k,out⟩),mark s.dirty (instSlot k) 8192⟩
theorem inst_write_valid (db : InstDb) (s : InstState) (k : Key) (out : VExpr)
    (v : InstValid db s) (h : instExpected db k=some out) :
    InstValid db (instWrite s k out) := by
  refine ⟨dirty_write_valid _ _ _ _ _ v.1 (inst_slot_bound k),?_⟩
  intro i e he
  change writeSlot s.table (instSlot k) (some ⟨k,out⟩) i=some e at he
  unfold writeSlot at he
  split at he
  · cases he
    exact h
  · exact v.2 _ _ he
def instStep (db : InstDb) (s : InstState) (k : Key) : Option (VExpr × InstState) := do
  if !(parseApp ExactApp.instRust AppGrammar.instRust && parseApp ExactApp.instMissRust AppGrammar.instMissRust) then none else
  if !liveKey k then none else
  match s.table (instSlot k) with
  | some e => if e.key=k then some (e.out,s) else (instExpected db k).map fun r=>(r,instWrite s k r)
  | none => (instExpected db k).map fun r=>(r,instWrite s k r)
theorem inst_step_sound (db : InstDb) (s next : InstState) (k : Key) (out : VExpr)
    (v : InstValid db s) (h : instStep db s k=some (out,next)) :
    instExpected db k=some out ∧ InstValid db next := by
  simp only [instStep,source_inst,source_inst_miss, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · cases he : s.table (instSlot k) with
    | none =>
      rw [he] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r,hr,hpair⟩ := h
      cases hpair
      exact ⟨hr,inst_write_valid _ _ _ _ v hr⟩
    | some e =>
      rw [he] at h
      by_cases hk : e.key=k
      · simp [hk] at h
        obtain ⟨hout,hnext⟩ := h
        subst out;subst next
        exact ⟨hk ▸ v.2 _ _ he,v⟩
      · simp only [hk,↓reduceIte,Option.map_eq_some_iff] at h
        obtain ⟨r,hr,hpair⟩ := h
        cases hpair
        exact ⟨hr,inst_write_valid _ _ _ _ v hr⟩
def instClear (s : InstState) : InstState := ⟨clearDirty s.dirty s.table,DirtyState.empty⟩
theorem inst_clear_exact (db : InstDb) (s : InstState) (v : InstValid db s) :
    instClear s=InstState.empty := by
  unfold instClear InstState.empty
  rw [dirty_clear_empty _ _ _ v.1]
/-- Clearing erases every cached result before arbitrary semantic ID reuse.
No cache hit after clearing inherits a stale closure or argument. -/
theorem inst_clear_reuse (db newDb : InstDb) (s : InstState) (v : InstValid db s) :
    InstValid newDb (instClear s) := by
  rw [inst_clear_exact _ _ v]
  exact inst_empty_valid newDb
#print axioms inst_slot_bound
#print axioms inst_empty_valid
#print axioms inst_write_valid
#print axioms inst_step_sound
#print axioms inst_clear_exact
#print axioms inst_clear_reuse
end RustApp
