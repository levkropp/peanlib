import PairedIdTable
import ProjectedRehash
namespace PairedRehash
open RustMemo PairedWordStorage PairedIdTable

def arrayRehashOne (bits : Nat) (a : Array Word) (entry : Slot) : Option (Array Word) :=
  if entry.1=0 then some a else do
    let .vacant j ← arrayFind bits a entry.2 (fun _ => false) | none
    some (writeSlot a j entry)

theorem array_rehash_one_eq (bits : Nat) (a : Array Word) (f : Slots) (entry : Slot)
    (h : Rep (cap bits) a f) :
    arrayRehashOne bits a entry = (RustIdTable.rehashOne bits f entry).map (encode (cap bits)) := by
  unfold arrayRehashOne RustIdTable.rehashOne
  by_cases hz : entry.1=0
  · simp only [hz,if_true,Option.map_some]
    exact congrArg some (rep_unique _ _ _ f h (encode_rep _ f))
  · simp only [hz,if_false]
    rw [array_find_eq bits a f entry.2 (fun _ => false) h]
    cases hs : RustIdTable.sourceFind bits f entry.2 (fun _ => false) with
    | none => rfl
    | some out =>
      cases out with
      | hit id => rfl
      | vacant j =>
        have hv := RustIdTable.source_find_sound bits f entry.2 (fun _=>false) (.vacant j) hs
        have hj : j<cap bits := hv.1
        change some (writeSlot a j entry) = some (encode (cap bits) (modelWrite f j entry))
        exact congrArg some (write_equals_encoded_model _ a f j entry h hj)

def arrayRehash (bits : Nat) : Array Word → List Slot → Option (Array Word)
  | a, [] => some a
  | a,e::es => do
    let next ← arrayRehashOne bits a e
    arrayRehash bits next es

theorem array_rehash_eq (bits : Nat) (a : Array Word) (f : Slots) (entries : List Slot)
    (h : Rep (cap bits) a f) :
    arrayRehash bits a entries = (RustIdTable.rehash bits f entries).map (encode (cap bits)) := by
  induction entries generalizing a f with
  | nil =>
    simp only [arrayRehash,RustIdTable.rehash,Option.map_some]
    exact congrArg some (rep_unique _ _ _ f h (encode_rep _ f))
  | cons e es ih =>
    unfold arrayRehash RustIdTable.rehash
    rw [array_rehash_one_eq bits a f e h]
    cases hs : RustIdTable.rehashOne bits f e with
    | none => rfl
    | some f' => exact ih (encode (cap bits) f') f' (encode_rep _ f')

def arrayGrow (bits : Nat) (old : Array Word) : Option (Array Word) :=
  arrayRehash (bits+1) (encode (cap (bits+1)) (fun _ => (0,0))) ((List.range (cap bits)).map (readSlot old))

theorem array_grow_eq (bits : Nat) (old : Array Word) (f : Slots)
    (h : Rep (cap bits) old f) :
    arrayGrow bits old = (RustIdTable.grow bits f).map (encode (cap (bits+1))) := by
  have hm : (List.range (cap bits)).map (readSlot old) = (List.range (cap bits)).map f := by
    apply List.map_congr_left
    intro i hi
    exact h.2 i (List.mem_range.mp hi)
  unfold arrayGrow RustIdTable.grow
  rw [hm]
  apply array_rehash_eq
  exact encode_rep _ _

theorem array_grow_rep (bits : Nat) (old : Array Word) (f f' : Slots) (next : Array Word)
    (h : Rep (cap bits) old f) (hf : RustIdTable.grow bits f=some f') (hn : arrayGrow bits old=some next) :
    Rep (cap (bits+1)) next f' := by
  rw [array_grow_eq bits old f h,hf] at hn
  have he : encode (cap (bits+1)) f'=next := Option.some.inj hn
  rw [← he]
  exact encode_rep _ _

theorem array_grow_size (bits : Nat) (old next : Array Word) (h : old.size=2*cap bits)
    (hg : arrayGrow bits old=some next) : next.size=2*cap (bits+1) := by
  have hr : Rep (cap bits) old (readSlot old) := ⟨h,fun _ _=>rfl⟩
  rw [array_grow_eq bits old (readSlot old) hr] at hg
  cases hg' : RustIdTable.grow bits (readSlot old) with
  | none => simp [hg'] at hg
  | some f =>
    have he : encode (cap (bits+1)) f=next := by simpa [hg'] using hg
    rw [← he,encode_size]

#print axioms array_rehash_one_eq
#print axioms array_rehash_eq
#print axioms array_grow_eq
#print axioms array_grow_rep
#print axioms array_grow_size
end PairedRehash
