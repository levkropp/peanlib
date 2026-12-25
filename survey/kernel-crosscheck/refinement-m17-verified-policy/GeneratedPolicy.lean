import VerifiedPolicy
namespace GeneratedPolicy
-- exact Rust source SHA256 96b2a26306b741df94fd687b008211f70c6f48ccef06bf1e13cc6b1ff3dfb201
def loadChoice (name target : Nat) (stock : Bool) (probe : Option Nat) : Nat := (if (name == target) then 2 else (if stock then 1 else (if ((probe == (some name)) && (decide (name ≥ 2147483648))) then 3 else 0)))
def valueChoice (loaded has_value : Bool) : Bool := (loaded && has_value)
def missingDenied (name target : Nat) : Bool := (name != target)
def registrationChoice (worker_ok denied native target_fresh : Bool) : Bool := (((worker_ok && (!denied)) && (!native)) && target_fresh)
def stickyFailure (previous failure : Bool) : Bool := (previous || failure)
def declCacheHit (request cached : Nat) (present : Bool) : Bool := ((request == cached) && present)
def arenaChoice (used capacity max : Nat) : Nat × Nat := (if (decide (used < capacity)) then (1, used) else (if (((used == capacity) && (decide (capacity > 0))) && (decide (capacity ≤ (max / 2)))) then (2, (capacity * 2)) else (0, 0)))
def declCacheSlot (n : BitVec 32) : Nat := ((n * 0x9e3779b9#32) >>> 20).toNat

theorem load_source_equiv (n t : Nat) (s : Bool) (p : Option Nat) :
    loadChoice n t s p = VerifiedPolicy.loadChoice n t s p := by
  by_cases ht : n=t <;> cases s <;>
    by_cases hp : p=some n ∧ n≥2147483648 <;> simp [loadChoice,VerifiedPolicy.loadChoice,ht,hp,Bool.and_eq_true]
theorem value_source_equiv (a b : Bool) :
    valueChoice a b = VerifiedPolicy.valueChoice a b := rfl
theorem missing_source_equiv (a b : Nat) :
    missingDenied a b = true ↔ a ≠ b := by simp [missingDenied]
theorem final_source_equiv (a b c d : Bool) :
    registrationChoice a b c d = VerifiedPolicy.registrationChoice a b c d := rfl
theorem sticky_source_equiv (a b : Bool) :
    stickyFailure a b = true ↔ a=true ∨ b=true := by simp [stickyFailure]
theorem cache_source_equiv (a b : Nat) (p : Bool) :
    declCacheHit a b p = VerifiedPolicy.declCacheHit a b p := by by_cases h : a=b <;> simp [declCacheHit,VerifiedPolicy.declCacheHit,h]
theorem slot_source_equiv (n : BitVec 32) :
    declCacheSlot n = (VerifiedPolicy.declCacheSlot n).toNat := rfl
theorem arena_source_equiv (u c m : Nat) :
    arenaChoice u c m = VerifiedPolicy.arenaChoice u c m := by
  by_cases h : u<c <;> by_cases h₂ : u=c ∧ c>0 ∧ c≤m/2 <;>
    simp [arenaChoice,VerifiedPolicy.arenaChoice,h,h₂,Bool.and_eq_true] <;> omega
#print axioms load_source_equiv
#print axioms value_source_equiv
#print axioms missing_source_equiv
#print axioms final_source_equiv
#print axioms sticky_source_equiv
#print axioms cache_source_equiv
#print axioms slot_source_equiv
#print axioms arena_source_equiv
end GeneratedPolicy
