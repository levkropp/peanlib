import Replay
import PowerView
namespace Peanlib.FermatExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev CleanProbable (n b:Nat) := n∣Nat.pow b (n-1)-1
abbrev CleanFermat (n b:Nat) := CleanProbable n b ∧ ¬factorPrime n ∧ 1<n
theorem coprimeP : ∀ {n b:Nat}, CleanProbable n b→1≤n→1≤b→Nat.gcd n b=1 := by
  intro n b h hn hb
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro cop other
  have hc:=cop n b (n-1) (Nat.pow b (n-1)) (Nat.pow b (n-1)-1) ((nLeIff _ _).mpr hn) ((nLeIff _ _).mpr hb) ((nsubIff _ _ _).mpr rfl) (powerWitness app b (n-1)) ((nsubIff _ _ _).mpr rfl) ((nDvdIff _ _).mpr h)
  exact deny ((nCoprimeIff _ _).mp hc)
theorem probableMod : ∀ (n:Nat) {b:Nat}, 1≤b→(CleanProbable n b ↔ Nat.pow b (n-1)%n=1%n) := by
  intro n b hb
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro cop rest; apply rest; intro mod base
  exact deny ((nBiIff (nDvdIff _ _) (nModEqIff _ _ _)).mp (mod n b (n-1) (Nat.pow b (n-1)) (Nat.pow b (n-1)-1) ((nLeIff _ _).mpr hb) ((nsubIff _ _ _).mpr rfl) (powerWitness app b (n-1)) ((nsubIff _ _ _).mpr rfl)))
theorem coprimeF : ∀ {n b:Nat}, CleanFermat n b→1≤b→Nat.gcd n b=1 := fun h hb=>coprimeP h.1 (Nat.le_of_lt h.2.2) hb
theorem fermatOne : ∀ {n:Nat}, 1<n→¬factorPrime n→CleanFermat n 1 := by
  intro n hn hp
  refine ⟨?_,hp,hn⟩
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro cop rest; apply rest; intro mod base
  exact deny ((nDvdIff _ _).mp (base n (n-1) (Nat.pow 1 (n-1)) (Nat.pow 1 (n-1)-1) ((nsubIff _ _ _).mpr rfl) (powerWitness app 1 (n-1)) ((nsubIff _ _ _).mpr rfl)))
end Peanlib.FermatExact
#print axioms Peanlib.FermatExact.coprimeP
#print axioms Peanlib.FermatExact.probableMod
#print axioms Peanlib.FermatExact.coprimeF
#print axioms Peanlib.FermatExact.fermatOne
