import RangeMembership
import ExtraExactNormalized
import Mathlib.NumberTheory.PrimeCounting
namespace Peanlib.PrimeSetsExact
open Peanlib.PrimeCountingView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def primeList (k:Nat) : List Nat := (List.range k).filter primeTest

theorem filterMember (f:Nat→Bool) (xs:List Nat) (p:Nat) : p ∈ xs.filter f ↔ p∈xs ∧ f p=true := by
  induction xs with
  | nil=>
    constructor
    · intro h;cases h
    · intro h;cases h.1
  | cons a xs ih=>
    cases e : f a with
    | false=>
      change p ∈ (match f a with | true=>a::xs.filter f | false=>xs.filter f) ↔ p∈a::xs ∧ f p=true
      rw [e]
      change p∈xs.filter f↔p∈a::xs ∧ f p=true
      constructor
      · intro h
        have h' := ih.mp h
        exact ⟨.tail a h'.1,h'.2⟩
      · intro h
        have hp := h.2
        cases h.1 with
        | head=>rw [e] at hp;cases hp
        | tail _ t=>exact ih.mpr ⟨t,hp⟩
    | true=>
      change p ∈ (match f a with | true=>a::xs.filter f | false=>xs.filter f) ↔ p∈a::xs ∧ f p=true
      rw [e]
      change p∈a::xs.filter f↔p∈a::xs ∧ f p=true
      constructor
      · intro h
        cases h with
        | head=>exact ⟨.head _,e⟩
        | tail _ t=>exact ⟨.tail _ (ih.mp t).1,(ih.mp t).2⟩
      · intro h
        have hp:=h.2
        cases h.1 with
        | head=>exact .head _
        | tail _ t=>exact .tail _ (ih.mpr ⟨t,hp⟩)

theorem predicate (p:Nat) : primeTest p=true ↔ Peanlib.MathlibView.prime p :=
  ⟨fun h=>@of_decide_eq_true _ (Peanlib.FactorizationView.primeDecision p) h,
    fun h=>@decide_eq_true _ (Peanlib.FactorizationView.primeDecision p) h⟩

theorem mem_primesBelow {k n:Nat} : n∈primeList k ↔ n<k ∧ Peanlib.MathlibView.prime n := by
  constructor
  · intro h
    have x := (filterMember primeTest (List.range k) n).mp h
    exact ⟨(Peanlib.PrimeRangeExact.mem k n).mp x.1,(predicate n).mp x.2⟩
  · intro h
    exact (filterMember primeTest (List.range k) n).mpr
      ⟨(Peanlib.PrimeRangeExact.mem k n).mpr h.1,(predicate n).mpr h.2⟩

theorem mem_primesLE {p n:Nat} : p∈primeList (n+1) ↔ p≤n ∧ Peanlib.MathlibView.prime p := by
  constructor
  · intro h;have a:=mem_primesBelow.mp h;exact ⟨Nat.le_of_lt_succ a.1,a.2⟩
  · intro h;exact mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h.1,h.2⟩

theorem prime_of_mem_primesBelow {p n:Nat} (h:p∈primeList n) : Peanlib.MathlibView.prime p := (mem_primesBelow.mp h).2
theorem prime_of_mem_primesLE {p n:Nat} (h:p∈primeList (n+1)) : Peanlib.MathlibView.prime p := (mem_primesLE.mp h).2
theorem lt_of_mem_primesBelow {p n:Nat} (h:p∈primeList n) : p<n := (mem_primesBelow.mp h).1
theorem le_of_mem_primesLE {p n:Nat} (h:p∈primeList (n+1)) : p≤n := (mem_primesLE.mp h).1
theorem one_lt_of_mem_primesBelow {p n:Nat} (h:p∈primeList n) : 1<p := Peanlib.MathlibView.lower p (prime_of_mem_primesBelow h)
theorem one_lt_of_mem_primesLE {p n:Nat} (h:p∈primeList (n+1)) : 1<p := Peanlib.MathlibView.lower p (prime_of_mem_primesLE h)
theorem two_le_of_mem_primesBelow {p n:Nat} (h:p∈primeList n) : 2≤p := one_lt_of_mem_primesBelow h
theorem two_le_of_mem_primesLE {p n:Nat} (h:p∈primeList (n+1)) : 2≤p := one_lt_of_mem_primesLE h
theorem notMem_primesBelow (n:Nat) : n∉primeList n :=
  fun h=>Nat.lt_irrefl n (lt_of_mem_primesBelow h)
theorem notMem_primesLE (n:Nat) : n+1∉primeList (n+1) := notMem_primesBelow (n+1)

theorem primesBelow_mono : ∀ {n m:Nat}, n≤m → ∀ {p:Nat}, p∈primeList n → p∈primeList m := by
  intro n m h p hp
  have a:=mem_primesBelow.mp hp
  exact mem_primesBelow.mpr ⟨Nat.lt_of_lt_of_le a.1 h,a.2⟩
theorem primesLE_mono : ∀ {n m:Nat}, n≤m → ∀ {p:Nat}, p∈primeList (n+1) → p∈primeList (m+1) := by
  intro n m h p hp
  have a:=mem_primesLE.mp hp
  exact mem_primesLE.mpr ⟨Nat.le_trans a.1 h,a.2⟩
end Peanlib.PrimeSetsExact
#print axioms Peanlib.PrimeSetsExact.mem_primesBelow
#print axioms Peanlib.PrimeSetsExact.mem_primesLE
#print axioms Peanlib.PrimeSetsExact.prime_of_mem_primesBelow
#print axioms Peanlib.PrimeSetsExact.prime_of_mem_primesLE
#print axioms Peanlib.PrimeSetsExact.lt_of_mem_primesBelow
#print axioms Peanlib.PrimeSetsExact.le_of_mem_primesLE
#print axioms Peanlib.PrimeSetsExact.one_lt_of_mem_primesBelow
#print axioms Peanlib.PrimeSetsExact.one_lt_of_mem_primesLE
#print axioms Peanlib.PrimeSetsExact.two_le_of_mem_primesBelow
#print axioms Peanlib.PrimeSetsExact.two_le_of_mem_primesLE
#print axioms Peanlib.PrimeSetsExact.notMem_primesBelow
#print axioms Peanlib.PrimeSetsExact.notMem_primesLE

#print axioms Peanlib.PrimeSetsExact.primesBelow_mono
#print axioms Peanlib.PrimeSetsExact.primesLE_mono
