import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem one_le_iff_ne_zero : ∀ {n : ENat}, ((1 : Nat) : ENat) ≤ n ↔ n ≠ ((0 : Nat) : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · exact ⟨fun _ h => Nat.noConfusion (congrArg code h),fun _ => WithBot.LE.bot_le _⟩
  case coe n =>
    constructor
    · intro h e
      exact (Replay.arithmetic n).mp ((castLE 1 n).mp h) (Nat.succ.inj (congrArg code e))
    · intro h
      exact (castLE 1 n).mpr ((Replay.arithmetic n).mpr (fun e => h (congrArg (fun a : Nat => (a : ENat)) e)))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.one_le_iff_ne_zero
