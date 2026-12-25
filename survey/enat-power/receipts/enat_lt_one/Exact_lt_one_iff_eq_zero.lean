import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem lt_one_iff_eq_zero : ∀ {n : ENat}, n < ((1 : Nat) : ENat) ↔ n = ((0 : Nat) : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.noConfusion (congrArg code h))
  case coe n =>
    constructor
    · intro h; exact congrArg (fun a : Nat => (a : ENat)) ((Replay.arithmetic n).mp ((castLT n 1).mp h))
    · intro h; exact (castLT n 1).mpr ((Replay.arithmetic n).mpr (Nat.succ.inj (congrArg code h)))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.lt_one_iff_eq_zero
