import Grow
namespace RustMemo
open RustApp
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem reset_filled_bound {K V : Type} (s next : MapState K V) (keepBits : Nat)
    (d : DirtyValidMap s) (h : sourceReset s keepBits=some next) :
    ∀ i∈next.filled,i<cap next.bits := by
  simp only [sourceReset,source_reset,source_clear,Bool.and_self,↓reduceIte] at h
  split at h
  · cases h;simp [MapState.empty]
  · split at h
    · cases h;simp
    · cases h;exact d.1

theorem reset_valid_other {K V : Type} (hash other : K→UInt32) (judg otherJudg : K→V→Prop)
    (s next : MapState K V) (keepBits : Nat)
    (v : MapValid hash judg s) (h : sourceReset s keepBits=some next) :
    MapValid other otherJudg next := by
  have htable := reset_empty_table _ _ _ v.2 h
  refine ⟨?_,⟨reset_filled_bound _ _ _ v.2 h,?_⟩⟩
  · intro i e he;rw [htable] at he;cases he
  · intro i e he;rw [htable] at he;cases he

/-- Reachability is across arbitrary finite source-mode insert/grow/reset
sequences. Every nonempty value was actually inserted with independently
verified judgment. A reset may change the meaning of all IDs. -/
inductive MapReach {K V : Type} [DecidableEq K] :
    (K→UInt32)→(K→V→Prop)→MapState K V→Prop where
  | empty (hash judg bits) : MapReach hash judg (MapState.empty K V bits)
  | insert {hash judg most s next k value} :
      MapReach hash judg s→judg k value→sourceInsert hash most s k value=some next→MapReach hash judg next
  | reset {hash other judg otherJudg s next bits} :
      MapReach hash judg s→sourceReset s bits=some next→MapReach other otherJudg next

theorem map_reachable_valid {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s : MapState K V) (r : MapReach hash judg s) : MapValid hash judg s := by
  induction r with
  | empty => exact map_empty_valid _ _ _
  | insert _ kv h ih => exact source_insert_valid _ _ _ _ _ _ _ ih kv h
  | reset _ h ih => exact reset_valid_other _ _ _ _ _ _ _ ih h

theorem reachable_get_sound {K V : Type} [DecidableEq K] (hash : K→UInt32) (judg : K→V→Prop)
    (s : MapState K V) (k : K) (value : V) (r : MapReach hash judg s)
    (h : sourceGet s.bits s.table hash k=some value) : judg k value :=
  map_get_sound _ _ _ _ _ (map_reachable_valid _ _ _ r) h

#print axioms reset_filled_bound
#print axioms reset_valid_other
#print axioms map_reachable_valid
#print axioms reachable_get_sound
end RustMemo
