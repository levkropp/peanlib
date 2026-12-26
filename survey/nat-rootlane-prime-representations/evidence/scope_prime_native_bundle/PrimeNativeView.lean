import FactorView
import Mathlib.Data.Nat.Prime.Defs
namespace Peanlib.PrimeNativeView
open Peanlib.Compare Peanlib.ScopeListSum
abbrev GPPA (p:Nat) := NPair (p≠0) (NPair (p≠1) (∀ a b:Nat,DvdGraphPA p (a*b)→(DvdGraphPA p a→False)→DvdGraphPA p b))
abbrev IrredPA (p:Nat) := NPair (p≠1) (∀ a b:Nat,p=a*b→(a=1→False)→b=1)
abbrev CleanGenericPrime (p:Nat) := p≠0 ∧ ¬ factorUnit p ∧ ∀ a b:Nat,p∣a*b→p∣a∨p∣b
abbrev GenericLaw := ∀ p:Nat,NPair (PrimePA p→GPPA p) (GPPA p→PrimePA p)
abbrev IrredLaw := ∀ p:Nat,NPair (PrimePA p→IrredPA p) (IrredPA p→PrimePA p)
abbrev Bundle := NPair GenericLaw IrredLaw
theorem primePAIff (p:Nat) : PrimePA p ↔ factorPrime p := ⟨primePAValue p,primePAFromValue p⟩
theorem gppIff (p:Nat) : GPPA p ↔ CleanGenericPrime p := by
  constructor
  · intro g; refine ⟨?_,?_,?_⟩
    · intro hz; apply g; intro no0 _; exact no0 hz
    · intro u; apply g; intro _ rest; apply rest; intro no1 _; exact no1 ((factorUnitOne _).mp u)
    · intro a b hd
      let : Decidable (p∣a) := cleanDvdDec p a
      by_cases ha:p∣a
      · exact Or.inl ha
      · apply Or.inr; apply Stable.take; intro deny
        apply g; intro _ rest; apply rest; intro _ law
        exact deny ((nDvdIff _ _).mp (law a b ((nDvdIff _ _).mpr hd) (fun h=>ha ((nDvdIff _ _).mp h))))
  · intro h deny; apply deny h.1; intro rest; apply rest (fun e=>h.2.1 ((factorUnitOne _).mpr e))
    intro a b hd noLeft
    cases h.2.2 a b ((nDvdIff _ _).mp hd) with
    | inl ha => exact False.elim (noLeft ((nDvdIff _ _).mpr ha))
    | inr hb => exact (nDvdIff _ _).mpr hb
theorem irIff (p:Nat) : IrredPA p ↔ factorPrime p := by
  constructor
  · intro h
    constructor
    · intro unit; apply h; intro no1 _; exact no1 ((factorUnitOne _).mp unit)
    · intro a b e
      by_cases ha:a=1
      · exact Or.inl ((factorUnitOne _).mpr ha)
      · apply Or.inr; apply (factorUnitOne _).mpr; apply Stable.take; intro deny
        apply h; intro _ law
        exact deny (law a b e ha)
  · intro h deny; apply deny (fun e=>h.not_isUnit ((factorUnitOne _).mpr e))
    intro a b e ha
    cases h.isUnit_or_isUnit e with
    | inl ua => exact False.elim (ha ((factorUnitOne _).mp ua))
    | inr ub => exact (factorUnitOne _).mp ub
instance primeStable (p:Nat) : Stable (factorPrime p) := ⟨fun h=>(primePAIff p).mp (Stable.take fun no=>h fun hp=>no ((primePAIff p).mpr hp))⟩
instance genericStable (p:Nat) : Stable (CleanGenericPrime p) := ⟨fun h=>(gppIff p).mp (Stable.take fun no=>h fun hp=>no ((gppIff p).mpr hp))⟩
end Peanlib.PrimeNativeView
#print axioms Peanlib.PrimeNativeView.primePAIff
#print axioms Peanlib.PrimeNativeView.gppIff
#print axioms Peanlib.PrimeNativeView.irIff
#print axioms Peanlib.PrimeNativeView.primeStable
#print axioms Peanlib.PrimeNativeView.genericStable

