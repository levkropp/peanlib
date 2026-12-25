import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem le_one_iff_eq_zero_or_eq_one : ∀ {n : ENat}, n ≤ ((1 : Nat) : ENat) ↔ n = ((0 : Nat) : ENat) ∨ n = ((1 : Nat) : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · constructor
    · intro h; cases h
    · intro h; exact h.elim (fun e => False.elim (Nat.noConfusion (congrArg code e))) (fun e => False.elim (Nat.noConfusion (congrArg code e)))
  case coe n =>
    have cert := Replay.arithmetic n
    constructor
    · intro h
      have p := cert.mp ((castLE n 1).mp h)
      by_cases h0 : n = 0
      · exact Or.inl (congrArg (fun a : Nat => (a : ENat)) h0)
      by_cases h1 : n = 1
      · exact Or.inr (congrArg (fun a : Nat => (a : ENat)) h1)
      exact False.elim (p ⟨h0,h1⟩)
    · intro h
      apply (castLE n 1).mpr
      apply cert.mpr
      intro p
      exact h.elim (fun e => p.1 (Nat.succ.inj (congrArg code e))) (fun e => p.2 (Nat.succ.inj (congrArg code e)))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.le_one_iff_eq_zero_or_eq_one
