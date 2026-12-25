import Lean
namespace RustWord
/-- These executable word models encode the exact checked-success branches
of Rust u64 add/mul, saturating subtraction, and explicit zero-divisor
handling in Natural. On overflow add/mul return none: the actual long-limb
fallback is NOT thereby verified. -/
def addChecked (a b : UInt64) : Option UInt64 :=
  if a.toNat+b.toNat < 2^64 then some (a+b) else none
def mulChecked (a b : UInt64) : Option UInt64 :=
  if a.toNat*b.toNat < 2^64 then some (a*b) else none
def subSat (a b : UInt64) : UInt64 :=
  if a.toNat < b.toNat then 0 else a-b
def divRem (a b : UInt64) : UInt64 × UInt64 :=
  if b=0 then (0,a) else (a/b,a%b)

theorem addChecked_sound (h : addChecked a b = some r) : r.toNat = a.toNat+b.toNat := by
  unfold addChecked at h
  split at h
  next hb =>
    cases h
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt hb]
  next => contradiction

theorem mulChecked_sound (h : mulChecked a b = some r) : r.toNat = a.toNat*b.toNat := by
  unfold mulChecked at h
  split at h
  next hb =>
    cases h
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt hb]
  next => contradiction

theorem subSat_sound (a b : UInt64) : (subSat a b).toNat = a.toNat-b.toNat := by
  unfold subSat
  split
  next h => simpa using (Nat.sub_eq_zero_of_le (Nat.le_of_lt h)).symm
  next h =>
    have ha:=a.toNat_lt
    have hb:=b.toNat_lt
    rw [UInt64.toNat_sub]
    have eq : 2^64-b.toNat+a.toNat = 2^64+(a.toNat-b.toNat) := by omega
    rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem divRem_sound (a b : UInt64) :
    (divRem a b).1.toNat = a.toNat / b.toNat ∧
    (divRem a b).2.toNat = a.toNat % b.toNat := by
  unfold divRem
  split
  next h => subst b; simp
  next _ => simp [UInt64.toNat_div,UInt64.toNat_mod]

theorem and_sound (a b : UInt64) : (a &&& b).toNat = a.toNat &&& b.toNat := UInt64.toNat_and a b
theorem or_sound (a b : UInt64) : (a ||| b).toNat = a.toNat ||| b.toNat := UInt64.toNat_or a b
theorem xor_sound (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat := UInt64.toNat_xor a b

/-- Small literal node stores low/high 32-bit halves. The exact decoding
is arithmetic; both halves read as nonnegative u32. -/
theorem combineHalves (lo hi : Nat) (hl : lo < 2^32) (hh : hi < 2^32) :
    lo + 2^32*hi < 2^64 := by omega

#print axioms addChecked_sound
#print axioms mulChecked_sound
#print axioms subSat_sound
#print axioms divRem_sound
#print axioms and_sound
#print axioms or_sound
#print axioms xor_sound
#print axioms combineHalves
/-- Exact mathematical contract of the source carrying_add primitive.
The low word is modular machine addition; carry is 1 iff the exact
sum reaches 2^64. The Rust standard primitive implementing this
contract remains part of source-to-machine correspondence. -/
def carryStep (a b : UInt64) (carry : Bool) : UInt64 × Bool :=
  let ci : UInt64 := if carry then 1 else 0
  ((a+b)+ci, decide (2^64 ≤ a.toNat+b.toNat+ci.toNat))

theorem carryStep_low (a b : UInt64) (carry : Bool) :
    (carryStep a b carry).1.toNat = (a.toNat+b.toNat+(if carry then 1 else 0)) % 2^64 := by
  cases carry <;> simp [carryStep,UInt64.toNat_add,Nat.mod_add_mod]

theorem carryStep_out (a b : UInt64) (carry : Bool) :
    (if (carryStep a b carry).2 then 1 else 0) =
      (a.toNat+b.toNat+(if carry then 1 else 0))/2^64 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases carry <;> simp [carryStep] <;> split <;> omega

#print axioms carryStep_low
#print axioms carryStep_out
end RustWord