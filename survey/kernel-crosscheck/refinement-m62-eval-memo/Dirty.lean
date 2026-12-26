import AppSource
namespace RustApp
open RustScope
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem source_dirty_mark : parseApp ExactApp.dirtyMark AppGrammar.dirtyMark=true := by rfl
theorem source_dirty_clear : parseApp ExactApp.dirtyClear AppGrammar.dirtyClear=true := by rfl
theorem source_inst_slots : parseApp ExactApp.instSlots AppGrammar.instSlots=true := by rfl
theorem source_inst_init : parseApp ExactApp.instInit AppGrammar.instInit=true := by rfl
theorem source_inst_clear : parseApp ExactApp.instClear AppGrammar.instClear=true := by rfl

structure DirtyState where
  slots : List Nat
  full : Bool
deriving DecidableEq

def DirtyState.empty : DirtyState := ⟨[],false⟩

def mark (d : DirtyState) (i cap : Nat) : DirtyState :=
  if d.full then d
  else if d.slots.length<cap/4 then ⟨d.slots++[i],false⟩
  else ⟨d.slots,true⟩

abbrev SlotCache (α : Type) := Nat→Option α
def emptySlots (α : Type) : SlotCache α := fun _=>none
def writeSlot {α : Type} (m : SlotCache α) (i : Nat) (v : Option α) : SlotCache α :=
  fun j=>if j=i then v else m j

def DirtyValid {α : Type} (cap : Nat) (d : DirtyState) (m : SlotCache α) : Prop :=
  (∀ i∈d.slots,i<cap) ∧ (∀ i v,m i=some v→i<cap ∧ (d.full=true ∨ i∈d.slots))

theorem dirty_empty_valid (α : Type) (cap : Nat) : DirtyValid cap DirtyState.empty (emptySlots α) := by
  refine ⟨by simp [DirtyState.empty],?_⟩
  intro i v h;cases h

theorem mark_old (d : DirtyState) (i cap j : Nat) (h : d.full=true ∨ j∈d.slots) :
    (mark d i cap).full=true ∨ j∈(mark d i cap).slots := by
  unfold mark
  split
  · exact h
  · split
    · simp_all
    · simp

theorem mark_new (d : DirtyState) (i cap : Nat) :
    (mark d i cap).full=true ∨ i∈(mark d i cap).slots := by
  unfold mark
  split
  · exact .inl (by assumption)
  · split <;> simp

theorem mark_bounds (d : DirtyState) (i cap : Nat)
    (old : ∀ j∈d.slots,j<cap) (hi : i<cap) : ∀ j∈(mark d i cap).slots,j<cap := by
  unfold mark
  split
  · exact old
  · split
    · intro j hj
      simp at hj
      rcases hj with hm|rfl
      · exact old j hm
      · exact hi
    · exact old

theorem dirty_write_valid {α : Type} (cap : Nat) (d : DirtyState) (m : SlotCache α)
    (i : Nat) (value : α) (old : DirtyValid cap d m) (hi : i<cap) :
    DirtyValid cap (mark d i cap) (writeSlot m i (some value)) := by
  refine ⟨mark_bounds _ _ _ old.1 hi,?_⟩
  intro j v hj
  unfold writeSlot at hj
  split at hj
  · rename_i he
    subst j
    exact ⟨hi,mark_new _ _ _⟩
  · exact ⟨(old.2 _ _ hj).1,mark_old _ _ _ _ (old.2 _ _ hj).2⟩

def clearSlots {α : Type} (m : SlotCache α) : List Nat→SlotCache α
  | [] => m
  | i::is => clearSlots (writeSlot m i none) is

theorem clear_slot_unchanged {α : Type} (m : SlotCache α) (ls : List Nat) (i : Nat) (h : i∉ls) :
    clearSlots m ls i=m i := by
  induction ls generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp at h
    rw [clearSlots,ih _ h.2]
    simp [writeSlot,h.1]

theorem clear_slot_member {α : Type} (m : SlotCache α) (ls : List Nat) (i : Nat) (h : i∈ls) :
    clearSlots m ls i=none := by
  induction ls generalizing m with
  | nil => cases h
  | cons x xs ih =>
    simp at h
    rcases h with rfl|hm
    · by_cases hh : i∈xs
      · exact ih _ hh
      · rw [clearSlots,clear_slot_unchanged _ _ _ hh]
        simp [writeSlot]
    · exact ih _ hm

def clearDirty {α : Type} (d : DirtyState) (m : SlotCache α) : SlotCache α :=
  if d.full then emptySlots α else clearSlots m d.slots

/-- Actual dirty-slot clear optimization erases every live former entry,
including duplicate mark slots and full-table threshold transition. -/
theorem dirty_clear_empty {α : Type} (cap : Nat) (d : DirtyState) (m : SlotCache α)
    (v : DirtyValid cap d m) : clearDirty d m=emptySlots α := by
  funext i
  unfold clearDirty
  split
  · rfl
  · rename_i hf
    by_cases hm : i∈d.slots
    · exact clear_slot_member _ _ _ hm
    · rw [clear_slot_unchanged _ _ _ hm]
      cases h : m i with
      | none => rfl
      | some x =>
        rcases (v.2 i x h).2 with hfull|hmem
        · contradiction
        · contradiction

#print axioms source_dirty_mark
#print axioms source_dirty_clear
#print axioms source_inst_slots
#print axioms source_inst_init
#print axioms source_inst_clear
#print axioms dirty_empty_valid
#print axioms mark_old
#print axioms mark_new
#print axioms mark_bounds
#print axioms dirty_write_valid
#print axioms clear_slot_unchanged
#print axioms clear_slot_member
#print axioms dirty_clear_empty
end RustApp
