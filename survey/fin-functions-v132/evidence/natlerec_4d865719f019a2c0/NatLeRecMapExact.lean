import NatLeRecExact
import Mathlib.Data.Nat.Basic
namespace Peanlib.NatLeRecMapExact
open Peanlib.NatLeRecExact
 theorem injective (c:Cert) {C : Nat → Sort u} {n m} (hnm : n ≤ m) (next : ∀ {k}, C k → C (k + 1))
    (hn : ∀ n, Function.Injective (@next n)) : Function.Injective (@Nat.leRecOn C n m hnm next) := by
  induction hnm with
  | refl => intro x y h; rw [recOnSelf c, recOnSelf c] at h; exact h
  | step hnm ih =>
    intro x y h
    rw [recOnSucc c hnm,recOnSucc c hnm] at h
    exact ih (hn _ h)
 theorem surjective (c:Cert) {C : Nat → Sort u} {n m} (hnm : n ≤ m) (next : ∀ {k}, C k → C (k + 1))
    (hn : ∀ n, Function.Surjective (@next n)) : Function.Surjective (@Nat.leRecOn C n m hnm next) := by
  induction hnm with
  | refl => intro x; refine ⟨x,?_⟩; exact recOnSelf c x
  | step hnm ih =>
    intro x
    obtain ⟨w,rfl⟩:=hn _ x
    obtain ⟨x,rfl⟩:=ih w
    exact ⟨x,recOnSucc c hnm x⟩
end Peanlib.NatLeRecMapExact
#print axioms Peanlib.NatLeRecMapExact.injective
#print axioms Peanlib.NatLeRecMapExact.surjective
