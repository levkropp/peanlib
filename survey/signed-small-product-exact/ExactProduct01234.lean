import ExactProduct123
namespace Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def prod4Order : List (Int×Int) := [(4,1),(1,4),(-4,-1),(-1,-4),(2,2),(-2,-2)]
theorem mem4Order (xy : Int×Int) : xy∈signedPairList 4 ↔ xy∈prod4Order := by
  constructor
  · intro h
    have h := (disjMem _ _).mpr h
    apply (disjMem _ _).mp
    change xy=(1,4) ∨ xy=(2,2) ∨ xy=(4,1) ∨ xy=(-1,-4) ∨ xy=(-2,-2) ∨ xy=(-4,-1) at h
    change xy=(4,1) ∨ xy=(1,4) ∨ xy=(-4,-1) ∨ xy=(-1,-4) ∨ xy=(2,2) ∨ xy=(-2,-2)
    cases h with
    | inl h => exact .inr (.inl h)
    | inr h =>
      cases h with
      | inl h => exact .inr (.inr (.inr (.inr (.inl h))))
      | inr h =>
        cases h with
        | inl h => exact .inl h
        | inr h =>
          cases h with
          | inl h => exact .inr (.inr (.inr (.inl h)))
          | inr h =>
            cases h with
            | inl h => exact .inr (.inr (.inr (.inr (.inr (h)))))
            | inr h =>
              exact .inr (.inr (.inl h))
  · intro h
    have h := (disjMem _ _).mpr h
    apply (disjMem _ _).mp
    change xy=(4,1) ∨ xy=(1,4) ∨ xy=(-4,-1) ∨ xy=(-1,-4) ∨ xy=(2,2) ∨ xy=(-2,-2) at h
    change xy=(1,4) ∨ xy=(2,2) ∨ xy=(4,1) ∨ xy=(-1,-4) ∨ xy=(-2,-2) ∨ xy=(-4,-1)
    cases h with
    | inl h => exact .inr (.inr (.inl h))
    | inr h =>
      cases h with
      | inl h => exact .inl h
      | inr h =>
        cases h with
        | inl h => exact .inr (.inr (.inr (.inr (.inr (h)))))
        | inr h =>
          cases h with
          | inl h => exact .inr (.inr (.inr (.inl h)))
          | inr h =>
            cases h with
            | inl h => exact .inr (.inl h)
            | inr h =>
              exact .inr (.inr (.inr (.inr (.inl h))))
theorem zeroPair (a b : Int) (h0 : a=0↔b=0) (h:a*b=0) : (a,b)=(0,0) := by
  by_cases e : a.natAbs=0
  · have ea := (absZeroPair a).mp e
    have eb := h0.mp ea
    exact congrArg₂ Prod.mk ea eb
  · have eb : b.natAbs≠0 := fun f=> e ((absZeroPair a).mpr (h0.mpr ((absZeroPair b).mp f)))
    have he : a.natAbs*b.natAbs=0 := (signedAbsMulPair a b).symm.trans (congrArg Int.natAbs h)
    exact False.elim (Nat.not_lt_zero _ (he ▸ Nat.mul_pos (Nat.pos_of_ne_zero e) (Nat.pos_of_ne_zero eb)))
theorem mul01234List : ∀ {a b : Int}, (a=0↔b=0) → (finiteDisj (a*b) [0,1,2,3,4] ↔ finiteDisj (a,b) prod01234) := by
  intro a b h0
  have e : prod01234 = (0,0)::(prod123++prod4Order) := rfl
  constructor
  · intro h
    apply (disjMem _ _).mpr
    rw [e]
    change a*b=0 ∨ a*b=1 ∨ a*b=2 ∨ a*b=3 ∨ a*b=4 at h
    cases h with
    | inl h => exact (zeroPair a b h0 h).symm ▸ List.Mem.head _
    | inr h =>
      have f : (a,b)∈prod123++prod4Order := by
        cases h with
        | inl h => exact genericAppendLeft _ ((disjMem _ _).mp (mul123Exact.mp (.inl h)))
        | inr h =>
          cases h with
          | inl h => exact genericAppendLeft _ ((disjMem _ _).mp (mul123Exact.mp (.inr (.inl h))))
          | inr h =>
            cases h with
            | inl h => exact genericAppendLeft _ ((disjMem _ _).mp (mul123Exact.mp (.inr (.inr h))))
            | inr h => exact genericAppendRight _ ((mem4Order _).mp (signedPairBackward 4 (a,b) ⟨h,fun e=>Nat.noConfusion (Int.ofNat.inj e)⟩))
      exact List.Mem.tail _ f
  · intro h
    have hm := (disjMem _ _).mp h
    rw [e] at hm
    change a*b=0 ∨ a*b=1 ∨ a*b=2 ∨ a*b=3 ∨ a*b=4
    cases hm with
    | head => exact .inl rfl
    | tail _ hm =>
      cases genericAppendCases hm with
      | inl h =>
        have f := mul123Exact.mpr ((disjMem _ _).mpr h)
        change a*b=1 ∨ a*b=2 ∨ a*b=3 at f
        exact .inr (f.elim Or.inl (fun e=>.inr (e.elim Or.inl (fun f=>.inr (.inl f)))))
      | inr h => exact .inr (.inr (.inr (.inr (signedPairForward 4 (a,b) ((mem4Order _).mpr h)).1)))
theorem mul01234Exact : ∀ {a b : Int} (_h : a=0↔b=0), (a*b=0 ∨ a*b=1 ∨ a*b=2 ∨ a*b=3 ∨ a*b=4) ↔ ((a,b)=(0,0) ∨ (a,b)=(1,1) ∨ (a,b)=(-1,-1) ∨ (a,b)=(1,2) ∨ (a,b)=(2,1) ∨ (a,b)=(-1,-2) ∨ (a,b)=(-2,-1) ∨ (a,b)=(1,3) ∨ (a,b)=(3,1) ∨ (a,b)=(-1,-3) ∨ (a,b)=(-3,-1) ∨ (a,b)=(4,1) ∨ (a,b)=(1,4) ∨ (a,b)=(-4,-1) ∨ (a,b)=(-1,-4) ∨ (a,b)=(2,2) ∨ (a,b)=(-2,-2)) := by
  intro a b h
  exact mul01234List h
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.mul01234Exact
