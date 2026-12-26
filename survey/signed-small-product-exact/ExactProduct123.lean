import FiniteProduct
namespace Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem mul123Exact : ∀ {a b : Int}, finiteDisj (a*b) [1,2,3] ↔ finiteDisj (a,b) prod123 := by
  intro a b
  have e : prod123 = signedPairList 1 ++ (signedPairList 2 ++ signedPairList 3) := rfl
  constructor
  · intro h
    apply (disjMem _ _).mpr
    rw [e]
    change a*b=1 ∨ a*b=2 ∨ a*b=3 at h
    cases h with
    | inl h => exact genericAppendLeft _ (signedPairBackward 1 (a,b) ⟨h,fun e=>Nat.noConfusion (Int.ofNat.inj e)⟩)
    | inr h =>
      cases h with
      | inl h => exact genericAppendRight _ (genericAppendLeft _ (signedPairBackward 2 (a,b) ⟨h,fun e=>Nat.noConfusion (Int.ofNat.inj e)⟩))
      | inr h => exact genericAppendRight _ (genericAppendRight _ (signedPairBackward 3 (a,b) ⟨h,fun e=>Nat.noConfusion (Int.ofNat.inj e)⟩))
  · intro h
    have hm := (disjMem _ _).mp h
    rw [e] at hm
    change a*b=1 ∨ a*b=2 ∨ a*b=3
    cases genericAppendCases hm with
    | inl m => exact .inl (signedPairForward 1 (a,b) m).1
    | inr m => exact .inr ((genericAppendCases m).elim (fun m=>.inl (signedPairForward 2 (a,b) m).1) (fun m=>.inr (signedPairForward 3 (a,b) m).1))
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.mul123Exact
