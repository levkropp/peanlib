import FinTableBase
import Mathlib.Data.Nat.Upto
namespace Peanlib.NatUptoExact
open Peanlib.FinTableBase
abbrev Cert := ∀ x y z q r:Nat, y+q=x → z+r=x → NLt y z → NLt r q
 theorem addSub {x y:Nat} (h:y≤x):y+(x-y)=x := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  exact (congrArg (fun z=>y+z) (readSub e)).symm.trans e
 theorem uptoBound {p:Nat→Prop} {x:Nat} (h:p x) (y:Nat.Upto p):y.val≤x := Nat.le_of_not_gt (fun he=>y.property _ he h)
 theorem decrease (c:Cert) {p:Nat→Prop} {x:Nat} (h:p x) {y z:Nat.Upto p} (hy:Nat.Upto.GT p z y):x-z.val<x-y.val :=
  (nLtIff _ _).mp (c x y.val z.val (x-y.val) (x-z.val) (addSub (uptoBound h y)) (addSub (uptoBound h z)) ((nLtIff _ _).mpr hy))
 theorem wellFounded (c:Cert) {p:Nat→Prop} (h:∃ x,p x):WellFounded (Nat.Upto.GT p) := by
  obtain ⟨x,hx⟩:=h
  have go:∀ k:Nat,∀ y:Nat.Upto p,x-y.val=k→Acc (Nat.Upto.GT p) y := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y e
      apply Acc.intro y
      intro z hz
      exact ih (x-z.val) (e ▸ decrease c hx hz) z rfl
  exact ⟨fun y=>go _ y rfl⟩
end Peanlib.NatUptoExact
#print axioms Peanlib.NatUptoExact.wellFounded
