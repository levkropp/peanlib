import ListUnitShape
import Mathlib.Data.List.Sublists
namespace Peanlib.ListSelectLength
open Peanlib.FinCountClean
open Peanlib.ListUnitShape
theorem auxOrigin {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) (x:β)
    (h:x∈List.sublistsLenAux k l f r) : (∃ s:List α,s.length=tally unit k ∧ x=f s) ∨ x∈r := by
  induction l generalizing k f r with
  | nil =>
    cases k with
    | zero =>
      change x∈f []::r at h
      cases h with
      | head => exact Or.inl ⟨[],rfl,rfl⟩
      | tail _ h => exact Or.inr h
    | succ k => exact Or.inr h
  | cons a l ih =>
    cases k with
    | zero =>
      change x∈f []::r at h
      cases h with
      | head => exact Or.inl ⟨[],rfl,rfl⟩
      | tail _ h => exact Or.inr h
    | succ k =>
      change x∈List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (fun s=>f (a::s)) r) at h
      cases ih (k+1) f _ h with
      | inl h => exact Or.inl h
      | inr h =>
        cases ih k (fun s=>f (a::s)) r h with
        | inr h => exact Or.inr h
        | inl h =>
          obtain ⟨s,hs,hx⟩ := h
          exact Or.inl ⟨a::s,congrArg Nat.succ hs,hx⟩
theorem selectLength (cert:Peanlib.FinSumClean.Cert) {α:Type u} (l s:List α) (k:Nat) (h:s∈List.sublistsLen k l) : s.length=k := by
  cases auxOrigin l k id [] s h with
  | inr h => cases h
  | inl h =>
    obtain ⟨t,ht,hs⟩ := h
    change s=t at hs
    exact (congrArg List.length hs).trans (ht.trans (unitIdentity cert k))
end Peanlib.ListSelectLength
#print axioms Peanlib.ListSelectLength.auxOrigin
#print axioms Peanlib.ListSelectLength.selectLength
