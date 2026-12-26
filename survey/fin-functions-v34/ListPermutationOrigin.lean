import ListPermRecClean
import ListPermutationLength
namespace Peanlib.ListPermutationOrigin
open Peanlib.ListPermRecClean
theorem aux2FirstLength {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).1.length=ys.length+ts.length := by
  induction ys generalizing f with
  | nil => exact (Nat.zero_add _).symm
  | cons a ys ih => exact (congrArg Nat.succ (ih (fun x=>f (a::x)))).trans (Nat.succ_add _ _).symm
theorem aux2Origin {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) (q:β)
    (h:q∈(List.permutationsAux2 t ts r ys f).2) : q∈r ∨ ∃ l:List α,l.length=ys.length+ts.length+1 ∧ f l=q := by
  induction ys generalizing f with
  | nil => exact Or.inl h
  | cons a ys ih =>
    let u := List.permutationsAux2 t ts r ys (fun x=>f (a::x))
    change q∈f (t::a::u.1)::u.2 at h
    cases h with
    | head =>
      apply Or.inr
      refine ⟨t::a::u.1,?_,rfl⟩
      change u.1.length+1+1=(ys.length+1)+ts.length+1
      rw [aux2FirstLength]
      exact (congrArg Nat.succ (Nat.succ_add ys.length ts.length)).symm
    | tail _ h =>
      cases ih (fun x=>f (a::x)) h with
      | inl h => exact Or.inl h
      | inr h =>
        obtain ⟨s,hs,e⟩ := h
        apply Or.inr
        refine ⟨a::s,?_,e⟩
        change s.length+1=(ys.length+1)+ts.length+1
        rw [hs]
        exact (congrArg Nat.succ (Nat.succ_add ys.length ts.length)).symm
theorem foldOrigin {α:Type u} (t:α) (ts:List α) (r L:List (List α)) (n:Nat)
    (hr:∀ q∈r,q.length=n+ts.length+1) (hL:∀ q∈L,q.length=n) (q:List α)
    (hq:q∈L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r) : q.length=n+ts.length+1 := by
  induction L with
  | nil => exact hr q hq
  | cons a L ih =>
    change q∈(List.permutationsAux2 t ts (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r) a id).2 at hq
    cases aux2Origin t ts a _ id q hq with
    | inl h => exact ih (fun p hp=>hL p (.tail _ hp)) h
    | inr h =>
      obtain ⟨s,hs,e⟩ := h
      change s=q at e
      subst q
      rw [hs,hL a (.head _)]
theorem auxMemberLength {α:Type u} (ts is:List α) : ∀ q∈permAuxCF ts is,q.length=ts.length+is.length := by
  apply recCF (C:=fun ts is=>∀ q∈permAuxCF ts is,q.length=ts.length+is.length)
  · intro is q h
    rw [auxNil] at h
    cases h
  · intro t ts is ih1 ih2 q h
    rw [auxCons] at h
    have hr : ∀ q∈permAuxCF ts (t::is),q.length=is.length+ts.length+1 := by
      intro q h
      have e := ih1 q h
      change q.length=ts.length+(is.length+1) at e
      exact e.trans ((congrArg (fun z=>z+1) (Nat.add_comm ts.length is.length)))
    have hL : ∀ q∈permCF is,q.length=is.length := by
      intro q h
      change q∈is::permAuxCF is [] at h
      cases h with
      | head => rfl
      | tail _ h => exact ih2 q h
    exact (foldOrigin t ts (permAuxCF ts (t::is)) (permCF is) is.length hr hL q h).trans
      ((congrArg (fun z=>z+1) (Nat.add_comm is.length ts.length)).trans (Nat.succ_add _ _).symm)
theorem permMemberLength {α:Type u} (l q:List α) (h:q∈permCF l) : q.length=l.length := by
  change q∈l::permAuxCF l [] at h
  cases h with
  | head => rfl
  | tail _ h => exact auxMemberLength l [] q h
end Peanlib.ListPermutationOrigin
#print axioms Peanlib.ListPermutationOrigin.aux2FirstLength
#print axioms Peanlib.ListPermutationOrigin.aux2Origin
#print axioms Peanlib.ListPermutationOrigin.foldOrigin
#print axioms Peanlib.ListPermutationOrigin.auxMemberLength
#print axioms Peanlib.ListPermutationOrigin.permMemberLength


