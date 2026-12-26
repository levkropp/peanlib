import ProjectedIdTable
import PairedWordStorage
namespace PairedIdTable
open RustMemo
open PairedWordStorage

def bridgeFound : PairedWordStorage.Found → RustIdTable.Found
  | .hit id => .hit id
  | .vacant i => .vacant i

theorem bridge_find_loop (bits : Nat) (f : PairedWordStorage.Slots) (hash : UInt32)
    (eq : UInt32 → Bool) (fuel i : Nat) :
    (probeSlots f (nextSlot bits) hash eq fuel i).map bridgeFound =
      RustIdTable.findLoop bits f hash eq fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    cases h : f i with
    | mk id stored =>
      simp only [probeSlots,RustIdTable.findLoop,h]
      split
      · rfl
      · split
        · rfl
        · exact ih (nextSlot bits i)

def arrayFind (bits : Nat) (a : Array Word) (hash : Word) (eq : Word → Bool) : Option RustIdTable.Found :=
  (probeWords a (nextSlot bits) hash eq (cap bits) (home bits hash)).map bridgeFound

theorem array_find_eq (bits : Nat) (a : Array Word) (f : PairedWordStorage.Slots)
    (hash : UInt32) (eq : UInt32 → Bool) (h : Rep (cap bits) a f) :
    arrayFind bits a hash eq = RustIdTable.sourceFind bits f hash eq := by
  unfold arrayFind RustIdTable.sourceFind
  rw [probe_rep (cap bits) a f (nextSlot bits) hash eq h (fun j _ => next_bound bits j) _ _ (home_bound bits hash)]
  exact bridge_find_loop bits f hash eq _ _

theorem array_find_sound (bits : Nat) (a : Array Word) (hash : UInt32) (eq : UInt32 → Bool)
    (hs : a.size=2*cap bits) (out : RustIdTable.Found) (h : arrayFind bits a hash eq=some out) :
    RustIdTable.OutcomeValid bits (readSlot a) hash eq out := by
  rw [array_find_eq bits a (readSlot a) hash eq ⟨hs,fun _ _ => rfl⟩] at h
  exact RustIdTable.source_find_sound _ _ _ _ _ h

theorem array_find_terminates (bits : Nat) (a : Array Word) (hash : UInt32) (eq : UInt32 → Bool)
    (hs : a.size=2*cap bits) (empty : ∃ j,j<cap bits ∧ (readSlot a j).1=0) :
    ∃ out,arrayFind bits a hash eq=some out := by
  rw [array_find_eq bits a (readSlot a) hash eq ⟨hs,fun _ _ => rfl⟩]
  exact RustIdTable.source_find_terminates _ _ _ _ empty

theorem array_find_after_write (bits : Nat) (a : Array Word) (f : PairedWordStorage.Slots)
    (hash : UInt32) (eq : UInt32 → Bool) (h : Rep (cap bits) a f)
    (j : Nat) (entry : Slot) (hj : j<cap bits) :
    arrayFind bits (writeSlot a j entry) hash eq = RustIdTable.sourceFind bits (modelWrite f j entry) hash eq :=
  array_find_eq bits _ _ hash eq (write_rep _ _ _ _ _ h hj)

#print axioms bridge_find_loop
#print axioms array_find_eq
#print axioms array_find_sound
#print axioms array_find_terminates
#print axioms array_find_after_write
end PairedIdTable
