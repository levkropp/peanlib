import Exact
import Mathlib.NumberTheory.FermatPsp
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.FilterExact

def tailFilter : Filter Nat where
  sets := fun s => ∃ a : Nat, ∀ b : Nat, a ≤ b → s b
  univ_sets := ⟨0, fun _ _ => True.intro⟩
  sets_of_superset := by
    intro x y hx hxy
    obtain ⟨a,ha⟩ := hx
    exact ⟨a, fun b hb => hxy (ha b hb)⟩
  inter_sets := by
    intro x y hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, fun n hn => ⟨ha n (Nat.le_trans (Nat.le_add_right a b) hn), hb n (Nat.le_trans (Nat.le_add_left b a) hn)⟩⟩

abbrev ExactFrequently (p : Nat → Prop) : Prop :=
  ¬ ∀ f : Filter Nat, (∀ g : Filter Nat, (∃ a : Nat, Filter.principal (fun b => a ≤ b) = g) →
    ∀ s : Nat → Prop, g.sets s → f.sets s) → f.sets (fun n => ¬ p n)

theorem exactFromUnbounded (p : Nat → Prop) (h : ∀ m : Nat, ∃ n : Nat, p n ∧ m ≤ n) : ExactFrequently p := by
  intro bad
  have absurd : tailFilter.sets (fun n => ¬ p n) := bad tailFilter (by
    intro g hg s hs
    obtain ⟨a,rfl⟩ := hg
    exact ⟨a, fun n hn => hs hn⟩)
  obtain ⟨a,ha⟩ := absurd
  obtain ⟨n,hp,hn⟩ := h a
  exact (ha n hn) hp

theorem exact : ∀ {b : Nat}, 1 ≤ b → ExactFrequently (fun n => Peanlib.PspInfiniteExact.CleanFermat n b) := by
  intro b hb
  exact exactFromUnbounded _ (Peanlib.PspInfiniteExact.infinite hb)

#print axioms tailFilter
#print axioms ExactFrequently
#print axioms exactFromUnbounded

#print axioms exact
end Peanlib.SemanticUpgrade.FilterExact
