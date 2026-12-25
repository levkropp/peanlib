import SignedNatAbsReplay
import SignedEncoding

namespace Peanlib.SignedEncoding

/-- Explicit finite search. This avoids the axioms in the stock Lean
    dependent Fin existential decision procedure. -/
def decideBound (P : Nat → Prop) (D : ∀ i, Decidable (P i)) :
    (k : Nat) → Decidable (∃ i, i < k ∧ P i)
  | 0 => .isFalse (fun ⟨i,hi,_⟩ => Nat.not_lt_zero i hi)
  | k+1 =>
    match decideBound P D k with
    | .isTrue h =>
      .isTrue (let ⟨i,hi,hp⟩ := h; ⟨i,Nat.lt_succ_of_lt hi,hp⟩)
    | .isFalse hn =>
      match D k with
      | .isTrue hk => .isTrue ⟨k,Nat.lt_succ_self k,hk⟩
      | .isFalse hnk => .isFalse (fun ⟨i,hi,hp⟩ =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (fun h => hn ⟨i,h,hp⟩) (fun h => hnk (h ▸ hp)))

/-- This is the exact ordinary interpretation of the checked arithmetic
    task. Finite search removes its negative translation constructively:
    whenever p+n=a both coordinates are bounded by a, so no global
    excluded-middle premise is needed. -/
theorem certified_natAbs_arithmetic (a : Nat) :
    ∃ p n : Nat, p*n=0 ∧ p+n=a := by
  let B : Prop := ∃ p : Nat, p < a+1 ∧ ∃ n : Nat, n < a+1 ∧ p*n=0 ∧ p+n=a
  let P : Prop := ∃ p n : Nat, p*n=0 ∧ p+n=a
  have hBP : B ↔ P := by
    constructor
    · intro ⟨p,_,n,_,h1,h2⟩
      exact ⟨p,n,h1,h2⟩
    · intro ⟨p,n,h1,h2⟩
      have hp : p < a+1 := Nat.lt_succ_of_le (h2 ▸ Nat.le_add_right p n)
      have hn : n < a+1 := Nat.lt_succ_of_le (h2 ▸ Nat.le_add_left n p)
      exact ⟨p,hp,n,hn,h1,h2⟩
  letI : Decidable B :=
    decideBound (fun p => ∃ n : Nat, n < a+1 ∧ p*n=0 ∧ p+n=a)
      (fun p => decideBound (fun n => p*n=0 ∧ p+n=a)
        (fun n => inferInstance) (a+1)) (a+1)
  letI : Decidable P := decidable_of_iff B hBP
  apply Decidable.byContradiction
  intro no
  apply Replay.exportedNegative a
  intro p hp
  apply hp
  intro n hn
  exact hn (fun h1 h2 => no ⟨p,n,h1,h2⟩)

/-- Exact theorem type of Mathlib/Data/Int/Basic.lean:57:
    Int.natAbs_surjective. No import or use of the original theorem. -/
theorem certified_Int_natAbs_surjective :
    Function.Surjective Int.natAbs :=
  natAbs_surjective_iff.mp certified_natAbs_arithmetic

end Peanlib.SignedEncoding

#print axioms Peanlib.SignedEncoding.decideBound
#print axioms Peanlib.SignedEncoding.certified_natAbs_arithmetic
#print axioms Peanlib.SignedEncoding.certified_Int_natAbs_surjective

