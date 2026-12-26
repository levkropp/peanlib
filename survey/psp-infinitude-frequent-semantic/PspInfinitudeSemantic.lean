import Exact
namespace Peanlib.PspInfinitudeSemantic
open Peanlib.PspInfiniteExact
open Filter
abbrev Coded : Prop := ∀ {b:Nat}, 1≤b→∀ m:Nat, ∃ n:Nat,CleanFermat n b ∧ m≤n
abbrev RawFrequent : Prop := ∀ {b:Nat}, 1≤b→Filter.Frequently (fun n:Nat=>Nat.FermatPsp n b) Filter.atTop
abbrev RawInfinite : Prop := ∀ {b:Nat}, 1≤b→Set.Infinite {n:Nat|Nat.FermatPsp n b}
theorem codedTarget : Coded := infinite
theorem frequentToCoded : RawFrequent→Coded := by
  intro h b hb m
  obtain ⟨n,hn,hp⟩ := Filter.frequently_atTop.mp (h hb) m
  exact ⟨n,hp,hn⟩
theorem codedToFrequent : Coded→RawFrequent := by
  intro h b hb
  apply Filter.frequently_atTop.mpr
  intro m
  obtain ⟨n,hp,hn⟩ := h hb m
  exact ⟨n,hn,hp⟩
theorem frequentEquivalence : RawFrequent↔Coded := ⟨frequentToCoded,codedToFrequent⟩
theorem infiniteToCoded : RawInfinite→Coded := by
  intro h
  apply frequentToCoded
  intro b hb
  exact Nat.frequently_atTop_iff_infinite.mpr (h hb)
theorem codedToInfinite : Coded→RawInfinite := by
  intro h b hb
  exact Nat.frequently_atTop_iff_infinite.mp (codedToFrequent h hb)
theorem infiniteEquivalence : RawInfinite↔Coded := ⟨infiniteToCoded,codedToInfinite⟩
end Peanlib.PspInfinitudeSemantic
#print axioms Peanlib.PspInfinitudeSemantic.codedTarget
#print axioms Peanlib.PspInfinitudeSemantic.frequentEquivalence
#print axioms Peanlib.PspInfinitudeSemantic.infiniteEquivalence
