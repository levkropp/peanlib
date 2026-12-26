namespace Peanlib.ScopeDerangements
open Peanlib.ScopeListSum
abbrev G (n z : Nat) :=
 NEx fun a => NEx fun b => NPair (Cell a b 0 1) (NPair (Cell a b 1 0)
   (NPair (∀ i x y, NLt (i+1) n → Cell a b i x → Cell a b (i+1) y →
      Cell a b (i+2) ((i+1)*(x+y))) (Cell a b n z)))
abbrev Cert := type_of% Replay.exportedNegative

theorem readG {n z : Nat} (p : G n z) : z = numDerangements n := by
  apply Decidable.byContradiction
  intro bad
  apply p
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero more
  apply more
  intro one rest
  apply rest
  intro next last
  have paired (i : Nat) (hi : i ≤ n) :
      Cell a b i (numDerangements i) ∧ (i+1 ≤ n → Cell a b (i+1) (numDerangements (i+1))) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      exact ⟨r hi,fun h => next i _ _ ((nLtIff _ _).mpr h) l (r hi)⟩
  exact bad (cellUnique last (paired n (Nat.le_refl _)).1)

theorem graphNative (total : ∀ n, NEx (G n)) (n : Nat) : G n (numDerangements n) :=
  fun no => total n fun z p => (readG p ▸ p : G n (numDerangements n)) no

theorem baseZeroPA (c : Cert) : numDerangements 0 = 1 := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro z rest
  exact bad (readG z).symm

theorem baseOnePA (c : Cert) : numDerangements 1 = 0 := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro z rest
  apply rest
  intro o rem
  exact bad (readG o).symm

theorem stepPA (c : Cert) (n : Nat) :
    numDerangements (n+2) = (n+1)*(numDerangements n + numDerangements (n+1)) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro z rest
  apply rest
  intro o rest
  apply rest
  intro total rest
  apply rest
  intro zero rest
  apply rest
  intro one rest
  apply rest
  intro uniq rest
  apply rest
  intro step last
  exact bad (last n _ _ _ (graphNative total n) (graphNative total (n+1)) (graphNative total (n+2)))
end Peanlib.ScopeDerangements
