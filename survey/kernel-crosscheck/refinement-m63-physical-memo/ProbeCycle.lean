import Probe
namespace RustMemo
set_option maxHeartbeats 8000000
def advance (bits : Nat) (i : Nat) : Nat→Nat
  | 0=>i
  | n+1=>advance bits (nextSlot bits i) n

theorem advance_exact (bits i n : Nat) (hi : i<cap bits) :
    advance bits i n=(i+n)%cap bits := by
  induction n generalizing i with
  | zero => simp [advance,Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [advance,ih _ (next_bound _ _),next_exact,Nat.mod_add_mod]
    congr 1
    omega

theorem cycle_reaches (bits i j : Nat) (hi : i<cap bits) (hj : j<cap bits) :
    ∃ n,n<cap bits ∧ advance bits i n=j := by
  by_cases h : i≤j
  · refine ⟨j-i,by omega,?_⟩
    rw [advance_exact _ _ _ hi]
    have e : i+(j-i)=j := by omega
    rw [e,Nat.mod_eq_of_lt hj]
  · refine ⟨cap bits-i+j,by omega,?_⟩
    rw [advance_exact _ _ _ hi]
    have e : i+(cap bits-i+j)=cap bits+j := by omega
    rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt hj]

/-- If an empty slot occurs within the remaining physical probe cycle,
the source-style bounded insertion search cannot exhaust its fuel.
The full native occupancy/half-load invariant is separate. -/
theorem target_finds_before_empty {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) (mayMatch : Bool) (fuel i n : Nat)
    (hn : n<fuel) (he : slots (advance bits i n)=none) :
    ∃ j,targetLoop bits slots h k mayMatch fuel i=some j := by
  induction n generalizing fuel i with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact ⟨i,by simp [targetLoop,show slots i=none from he]⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hi : slots i with
      | none => exact ⟨i,by simp [targetLoop,hi]⟩
      | some e =>
        by_cases hm : (mayMatch && fullKey e h k)=true
        · exact ⟨i,by simp [targetLoop,hi,hm]⟩
        · have hh : slots (advance bits (nextSlot bits i) n)=none := he
          obtain ⟨j,hj⟩ := ih fuel (nextSlot bits i) (by omega) hh
          exact ⟨j,by simp [targetLoop,hi,hm,hj]⟩

theorem target_fuel_sufficient {K V : Type} [DecidableEq K] (bits : Nat) (slots : Slots K V)
    (h : UInt32) (k : K) (mayMatch : Bool) (empty : ∃ i,i<cap bits ∧ slots i=none) :
    ∃ j,targetLoop bits slots h k mayMatch (cap bits) (home bits h)=some j := by
  obtain ⟨i,hi,he⟩ := empty
  obtain ⟨n,hn,hreach⟩ := cycle_reaches bits (home bits h) i (home_bound _ _) hi
  apply target_finds_before_empty _ _ _ _ _ _ _ _ hn
  rw [hreach,he]

#print axioms advance_exact
#print axioms cycle_reaches
#print axioms target_finds_before_empty
#print axioms target_fuel_sufficient
end RustMemo
