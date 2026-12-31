import PrimeNthNative
import Lean.Util.CollectAxioms
open Lean Elab Command
namespace Peanlib.SemanticUpgrade.PrimeLimitCore

abbrev lowerBoundFilter (f : Filter Nat) : Prop :=
  ∀ g : Filter Nat, (∃ a : Nat, Filter.principal (fun b=>a≤b)=g) → ∀ s : Nat→Prop, g.sets s → f.sets s
abbrev atTopMem (s : Nat→Prop) : Prop := ∀ f:Filter Nat, lowerBoundFilter f→f.sets s
abbrev cleanTendsto (g : Nat→Nat) : Prop := ∀ s:Nat→Prop, atTopMem s→atTopMem (fun n=>s (g n))
abbrev cleanBelow : Prop := cleanTendsto Peanlib.PrimeCountingView.countBelow
abbrev cleanInclusive : Prop := cleanTendsto Peanlib.PrimeCountingView.countLE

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

theorem tailLower : lowerBoundFilter tailFilter := by
  intro g hg s hs
  obtain ⟨a,rfl⟩ := hg
  exact ⟨a, fun n hn=>hs hn⟩

theorem positiveThresholdTendsto (g:Nat→Nat) (h:∀ a:Nat,∃ b:Nat,∀ n:Nat,b≤n→a≤g n) : cleanTendsto g := by
  intro s hs
  obtain ⟨a,ha⟩ := hs tailFilter tailLower
  obtain ⟨b,hb⟩ := h a
  intro f hf
  have bound : f.sets (fun n=>b≤n) := hf (Filter.principal (fun n=>b≤n)) ⟨b,rfl⟩ _ (fun _ hn=>hn)
  exact f.sets_of_superset bound (fun n hn=>ha (g n) (hb n hn))

open Peanlib.Compare

theorem tallyStepLe (test:Nat→Bool) (i:Nat) : tally test i ≤ tally test (i+1) := by
  change tally test i ≤ (if test i then (tally test i).succ else tally test i)
  cases test i with
  | false => exact Nat.le_refl _
  | true => exact Nat.le_succ _

theorem tallyMono (test:Nat→Bool) {a b:Nat} (h:a≤b) : tally test a ≤ tally test b := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  subst b
  clear h
  induction k with
  | zero=>exact Nat.le_refl _
  | succ k ih=>exact Nat.le_trans ih (tallyStepLe test (a+k))

theorem cleanCountMono {a b:Nat} (h:a≤b) : Peanlib.PrimeCountingView.countBelow a ≤ Peanlib.PrimeCountingView.countBelow b := by
  rw [Peanlib.PrimeCountingView.countBelowEq,Peanlib.PrimeCountingView.countBelowEq,countBelowTally,countBelowTally]
  exact tallyMono primeTest h

theorem positiveBelowFrom (total:PrimeCountTotal) (fac:FactorialTotal) (surj:PrimeCountSurjLaws) :
    ∀ a:Nat,∃ b:Nat,∀ n:Nat,b≤n→a≤Peanlib.PrimeCountingView.countBelow n := by
  intro a
  obtain ⟨b,e⟩:=countBelowConstructiveSurj total fac surj a
  refine ⟨b,?_⟩
  intro n hn
  have eq : Peanlib.PrimeCountingView.countBelow b=a := (Peanlib.PrimeCountingView.countBelowEq b).trans e
  exact eq ▸ cleanCountMono hn

theorem positiveInclusiveFrom (total:PrimeCountTotal) (fac:FactorialTotal) (surj:PrimeCountSurjLaws) :
    ∀ a:Nat,∃ b:Nat,∀ n:Nat,b≤n→a≤Peanlib.PrimeCountingView.countLE n := by
  intro a
  obtain ⟨b,h⟩:=positiveBelowFrom total fac surj a
  refine ⟨b,?_⟩
  intro n hn
  exact h (n+1) (Nat.le_trans hn (Nat.le_succ _))

#print axioms tallyStepLe
#print axioms tallyMono
#print axioms cleanCountMono
#print axioms positiveBelowFrom
#print axioms positiveInclusiveFrom
#print axioms Peanlib.PrimeCountingView.countBelow
#print axioms Peanlib.PrimeCountingView.countLE
#print axioms Peanlib.Compare.countBelowConstructiveSurj
#print axioms cleanBelow
#print axioms cleanInclusive
#print axioms tailFilter
#print axioms tailLower
#print axioms positiveThresholdTendsto
run_cmd liftTermElabM do
  let env ← getEnv
  for (old,new) in [(`Nat.tendsto_primeCounting',`Peanlib.SemanticUpgrade.PrimeLimitCore.cleanBelow),(`Nat.tendsto_primeCounting,`Peanlib.SemanticUpgrade.PrimeLimitCore.cleanInclusive)] do
    let some (.thmInfo t) := env.find? old | throwError "actual source absent"
    match Kernel.isDefEq env {} t.type (mkConst new) with
    | .ok b => IO.println s!"literal {old}: {b}"
    | .error _ => throwError "kernel exception"
end Peanlib.SemanticUpgrade.PrimeLimitCore