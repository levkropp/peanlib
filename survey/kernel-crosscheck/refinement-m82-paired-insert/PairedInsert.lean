import PairedRehash
import ProjectedInsert
namespace PairedInsert
open RustMemo PairedWordStorage PairedIdTable PairedRehash

structure ArrayState where
  bits : Nat
  words : Array Word
  len : Nat

def encodeState (s : RustIdTable.TableState) : ArrayState :=
  ⟨s.bits, encode (cap s.bits) s.slots, s.len⟩

def StateRep (a : ArrayState) (s : RustIdTable.TableState) : Prop :=
  a.bits=s.bits ∧ a.len=s.len ∧ Rep (cap s.bits) a.words s.slots

theorem encode_state_rep (s : RustIdTable.TableState) : StateRep (encodeState s) s :=
  ⟨rfl,rfl,encode_rep _ _⟩

def arrayInsertAt (a : ArrayState) (slot : Nat) (hash id : UInt32) : Option ArrayState :=
  if (a.len+1)*4>cap a.bits*3 then do
    let grown ← arrayGrow a.bits a.words
    let next ← arrayRehashOne (a.bits+1) grown (id+1,hash)
    some ⟨a.bits+1,next,a.len+1⟩
  else some ⟨a.bits,writeSlot a.words slot (id+1,hash),a.len+1⟩

theorem array_insert_eq (a : ArrayState) (s : RustIdTable.TableState) (slot : Nat)
    (hash id : UInt32) (h : StateRep a s) (hs : slot<cap s.bits) :
    arrayInsertAt a slot hash id = (RustIdTable.sourceInsertAt s slot hash id).map encodeState := by
  cases a with
  | mk ab words al =>
    cases s with
    | mk bits slots len =>
      rcases h with ⟨hb,hl,hr⟩
      change ab=bits at hb
      change al=len at hl
      subst ab; subst al
      change Rep (cap bits) words slots at hr
      by_cases g : (len+1)*4>cap bits*3
      · simp only [arrayInsertAt,RustIdTable.sourceInsertAt,if_pos g]
        rw [array_grow_eq bits words slots hr]
        cases hg : RustIdTable.grow bits slots with
        | none => rfl
        | some grown =>
          change (do
            let next ← arrayRehashOne (bits+1) (encode (cap (bits+1)) grown) (id+1,hash)
            some (ArrayState.mk (bits+1) next (len+1))) =
            (do
              let next ← RustIdTable.rehashOne (bits+1) grown (id+1,hash)
              some (RustIdTable.TableState.mk (bits+1) next (len+1))).map encodeState
          rw [array_rehash_one_eq (bits+1) (encode (cap (bits+1)) grown) grown (id+1,hash) (encode_rep _ _)]
          cases hs' : RustIdTable.rehashOne (bits+1) grown (id+1,hash) <;> rfl
      · simp only [arrayInsertAt,RustIdTable.sourceInsertAt,if_neg g,Option.map_some]
        change some (ArrayState.mk bits (writeSlot words slot (id+1,hash)) (len+1)) =
          some (ArrayState.mk bits (encode (cap bits) (modelWrite slots slot (id+1,hash))) (len+1))
        rw [write_equals_encoded_model _ words slots slot (id+1,hash) hr hs]

theorem array_insert_success_rep (a : ArrayState) (s s' : RustIdTable.TableState) (slot : Nat)
    (hash id : UInt32) (h : StateRep a s) (hs : slot<cap s.bits)
    (ha : arrayInsertAt a slot hash id=some a') (hb : RustIdTable.sourceInsertAt s slot hash id=some s') :
    StateRep a' s' := by
  rw [array_insert_eq a s slot hash id h hs,hb] at ha
  have he : encodeState s'=a' := Option.some.inj ha
  rw [← he]
  exact encode_state_rep _

theorem array_insert_size (a a' : ArrayState) (s : RustIdTable.TableState) (slot : Nat)
    (hash id : UInt32) (h : StateRep a s) (hs : slot<cap s.bits)
    (ha : arrayInsertAt a slot hash id=some a') : a'.words.size=2*cap a'.bits := by
  rw [array_insert_eq a s slot hash id h hs] at ha
  cases he : RustIdTable.sourceInsertAt s slot hash id with
  | none => simp [he] at ha
  | some s' =>
    have hf : encodeState s'=a' := by simpa [he] using ha
    rw [← hf]
    exact encode_size _ _

theorem array_insert_len (a a' : ArrayState) (slot : Nat) (hash id : UInt32)
    (ha : arrayInsertAt a slot hash id=some a') : a'.len=a.len+1 := by
  unfold arrayInsertAt at ha
  split at ha
  · cases hg : arrayGrow a.bits a.words with
    | none => simp [hg] at ha
    | some grown =>
      cases hr : arrayRehashOne (a.bits+1) grown (id+1,hash) with
      | none => simp [hg,hr] at ha
      | some next =>
        simp [hg,hr] at ha
        rw [← ha]
  · simp at ha
    rw [← ha]

#print axioms encode_state_rep
#print axioms array_insert_eq
#print axioms array_insert_success_rep
#print axioms array_insert_size
#print axioms array_insert_len
end PairedInsert
