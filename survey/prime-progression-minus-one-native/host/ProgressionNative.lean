import ProgressionGraph
import CountReplay
namespace Peanlib.PrimeProgressionNative
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem appendChecked : AppendLaw := Replay.exportedNegative
theorem codedAll : NPair (SurjPA 3 2) (NPair (SurjPA 4 3) (SurjPA 6 5)) :=
  CountReplay.exportedNegative
theorem coded3 : SurjPA 3 2 := by
  intro t no
  exact codedAll (fun h _ => h t no)
theorem coded4 : SurjPA 4 3 := by
  intro t no
  exact codedAll (fun _ h => h (fun p _ => p t no))
theorem coded6 : SurjPA 6 5 := by
  intro t no
  exact codedAll (fun _ h => h (fun _ p => p t no))

-- Reusable literal native Nat.count specializations; not generic Dirichlet.
abbrev Native3Target : Prop :=
  Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 2 [MOD 3]))
abbrev Native4Target : Prop :=
  Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 3 [MOD 4]))
abbrev Native6Target : Prop :=
  Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 5 [MOD 6]))
theorem count_mod_three_two_surjective : Native3Target := by
  exact (surjIff appendChecked 3 2).mp coded3
theorem count_mod_four_three_surjective : Native4Target := by
  exact (surjIff appendChecked 4 3).mp coded4
theorem count_mod_six_five_surjective : Native6Target := by
  exact (surjIff appendChecked 6 5).mp coded6

theorem equiv3 : Native3Target ↔ SurjPA 3 2 := (surjIff appendChecked 3 2).symm
theorem equiv4 : Native4Target ↔ SurjPA 4 3 := (surjIff appendChecked 4 3).symm
theorem equiv6 : Native6Target ↔ SurjPA 6 5 := (surjIff appendChecked 6 5).symm
end Peanlib.PrimeProgressionNative
#print axioms Peanlib.PrimeProgressionNative.appendChecked
#print axioms Peanlib.PrimeProgressionNative.codedAll
#print axioms Peanlib.PrimeProgressionNative.coded3
#print axioms Peanlib.PrimeProgressionNative.coded4
#print axioms Peanlib.PrimeProgressionNative.coded6
#print axioms Peanlib.PrimeProgressionNative.count_mod_three_two_surjective
#print axioms Peanlib.PrimeProgressionNative.count_mod_four_three_surjective
#print axioms Peanlib.PrimeProgressionNative.count_mod_six_five_surjective
#print axioms Peanlib.PrimeProgressionNative.equiv3
#print axioms Peanlib.PrimeProgressionNative.equiv4
#print axioms Peanlib.PrimeProgressionNative.equiv6

