import PrimitiveExact
import Mathlib.NumberTheory.PrimesCongruentOne
namespace Peanlib.PrimeProgressSemantic
open Filter
open scoped Nat
abbrev ArithmeticWitness : Prop := ∀ {k : Nat}, k ≠ 0 → ∀ n : Nat, ∃ p : Nat, Peanlib.NatPrimeProgressExact.PrimeCF p ∧ n < p ∧ p % k = 1 % k
abbrev RawFrequently : Prop := ∀ {k : Nat}, k ≠ 0 → ∃ᶠ p in (Filter.atTop : Filter Nat), Nat.Prime p ∧ p ≡ 1 [MOD k]
abbrev RawInfinite : Prop := ∀ {k : Nat}, k ≠ 0 → Set.Infinite {p : Nat | Nat.Prime p ∧ p ≡ 1 [MOD k]}

theorem codedTarget : ArithmeticWitness := by
  intro k hk n
  exact Peanlib.PrimeProgressExact.progression n hk

theorem frequentlyToCoded (raw : RawFrequently) : ArithmeticWitness := by
  intro k hk n
  obtain ⟨p, hnp, hp, hm⟩ := Filter.frequently_atTop.mp (@raw k hk) (n+1)
  exact ⟨p, hp, hnp, hm⟩

theorem codedToFrequently (coded : ArithmeticWitness) : RawFrequently := by
  intro k hk
  apply Filter.frequently_atTop.mpr
  intro n
  obtain ⟨p, hp, hnp, hm⟩ := @coded k hk n
  exact ⟨p, Nat.le_of_lt hnp, hp, hm⟩

theorem frequentlyEquivalence : RawFrequently ↔ ArithmeticWitness :=
  ⟨frequentlyToCoded, codedToFrequently⟩

theorem infiniteToCoded (raw : RawInfinite) : ArithmeticWitness :=
  frequentlyToCoded (fun {_} hk => Nat.frequently_atTop_iff_infinite.mpr (raw hk))

theorem codedToInfinite (coded : ArithmeticWitness) : RawInfinite :=
  fun {_} hk => Nat.frequently_atTop_iff_infinite.mp (codedToFrequently coded hk)

theorem infiniteEquivalence : RawInfinite ↔ ArithmeticWitness :=
  ⟨infiniteToCoded, codedToInfinite⟩
end Peanlib.PrimeProgressSemantic
#print axioms Peanlib.PrimeProgressSemantic.codedTarget
#print axioms Peanlib.PrimeProgressSemantic.frequentlyToCoded
#print axioms Peanlib.PrimeProgressSemantic.codedToFrequently
#print axioms Peanlib.PrimeProgressSemantic.frequentlyEquivalence
#print axioms Peanlib.PrimeProgressSemantic.infiniteToCoded
#print axioms Peanlib.PrimeProgressSemantic.codedToInfinite
#print axioms Peanlib.PrimeProgressSemantic.infiniteEquivalence
