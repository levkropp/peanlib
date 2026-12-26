import MapSource
import Dirty
namespace RustMemo
open RustApp
set_option maxHeartbeats 8000000
structure Entry (K V : Type) where
  hash : UInt32
  key : K
  value : V

def cap (bits : Nat) := 2^bits
def home (bits : Nat) (h : UInt32) : Nat :=
  ((h.toUInt64 * 0x9e3779b97f4a7c15) >>> 32).toNat &&& (cap bits-1)
def nextSlot (bits i : Nat) : Nat := (i+1) &&& (cap bits-1)
theorem cap_pos (bits : Nat) : 0<cap bits := Nat.pow_pos (by decide)
theorem home_bound (bits : Nat) (h : UInt32) : home bits h<cap bits := by
  unfold home cap
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem next_exact (bits i : Nat) : nextSlot bits i=(i+1)%cap bits := by
  simp [nextSlot,cap,Nat.and_two_pow_sub_one_eq_mod]
theorem next_bound (bits i : Nat) : nextSlot bits i<cap bits := by
  rw [next_exact]
  exact Nat.mod_lt _ (cap_pos bits)

abbrev Slots (K V : Type) := SlotCache (Entry K V)
def fullKey {K V : Type} [DecidableEq K] (e : Entry K V) (h : UInt32) (k : K) : Bool :=
  decide (e.hash=h ∧ e.key=k)

/-- Source get stops at the first empty slot or exact hash+key hit. Our
fuel equals physical table length; exhaustion rejects rather than looping.
This models successful finite probe soundness, not source termination. -/
def getLoop {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) : Nat→Nat→Option V
  | 0,_=>none
  | fuel+1,i=>match slots i with
    | none => none
    | some e=>if fullKey e h k then some e.value else getLoop bits slots h k fuel (nextSlot bits i)

theorem get_loop_sound {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) (fuel i : Nat) (v : V) (accept : getLoop bits slots h k fuel i=some v) :
    ∃ j e,slots j=some e ∧ e.hash=h ∧ e.key=k ∧ e.value=v := by
  induction fuel generalizing i with
  | zero => cases accept
  | succ fuel ih =>
    simp only [getLoop] at accept
    cases he : slots i with
    | none => simp [he] at accept
    | some e =>
      rw [he] at accept
      by_cases hk : fullKey e h k=true
      · simp only [hk,↓reduceIte] at accept
        have hk' : e.hash=h ∧ e.key=k := by simpa [fullKey] using hk
        exact ⟨i,e,he,hk'.1,hk'.2,Option.some.inj accept⟩
      · simp only [hk,↓reduceIte] at accept
        exact ih _ accept

/-- The exact finite successful get only returns a live full-key slot. -/
def sourceGet {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (hash : K→UInt32) (k : K) : Option V :=
  if parseApp ExactMap.getRust MapGrammar.getRust && parseApp ExactMap.homeRust MapGrammar.homeRust then
    if hash k=0 then none else getLoop bits slots (hash k) k (cap bits) (home bits (hash k))
  else none

theorem source_get_sound {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (hash : K→UInt32) (k : K) (v : V) (accept : sourceGet bits slots hash k=some v) :
    ∃ j e,slots j=some e ∧ e.hash=hash k ∧ e.key=k ∧ e.value=v := by
  simp only [sourceGet,source_get,source_home,Bool.and_self,↓reduceIte] at accept
  split at accept
  · cases accept
  · exact get_loop_sound _ _ _ _ _ _ _ accept

/-- Native insert returns the first empty or exact existing slot. Growth
uses the same walk with the existing-key match disabled. -/
def targetLoop {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) (mayMatch : Bool) : Nat→Nat→Option Nat
  | 0,_=>none
  | fuel+1,i=>match slots i with
    | none=>some i
    | some e=>if mayMatch && fullKey e h k then some i else targetLoop bits slots h k mayMatch fuel (nextSlot bits i)

theorem target_loop_sound {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) (mayMatch : Bool) (fuel i j : Nat) (hi : i<cap bits)
    (accept : targetLoop bits slots h k mayMatch fuel i=some j) :
    j<cap bits ∧ (slots j=none ∨ ∃ e,slots j=some e ∧ mayMatch=true ∧ e.hash=h ∧ e.key=k) := by
  induction fuel generalizing i with
  | zero => cases accept
  | succ fuel ih =>
    simp only [targetLoop] at accept
    cases he : slots i with
    | none => rw [he] at accept;cases accept;exact ⟨hi,.inl he⟩
    | some e =>
      rw [he] at accept
      by_cases hh : (mayMatch && fullKey e h k)=true
      · simp only [hh,↓reduceIte] at accept
        have hkeys : mayMatch=true ∧ (e.hash=h ∧ e.key=k) := by simpa [fullKey] using hh
        have hij := Option.some.inj accept
        subst j
        exact ⟨hi,.inr ⟨e,he,hkeys.1,hkeys.2.1,hkeys.2.2⟩⟩
      · simp only [hh,↓reduceIte] at accept
        exact ih _ (next_bound _ _) accept

#print axioms cap_pos
#print axioms home_bound
#print axioms next_exact
#print axioms next_bound
#print axioms get_loop_sound
#print axioms source_get_sound
#print axioms target_loop_sound
end RustMemo
