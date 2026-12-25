import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_eq_zero : ∀ {n : ENat}, ENat.toNat n = 0 ↔ n = ((0 : Nat) : ENat) ∨ n = (⊤ : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  case coe n =>
    constructor
    · intro h; exact Or.inl (injectCode ((Replay.arithmetic n).mpr h))
    · intro h
      cases h with
      | inl h => exact (Replay.arithmetic n).mp (congrArg code h)
      | inr h => exact False.elim (Nat.noConfusion (congrArg code h))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_eq_zero
