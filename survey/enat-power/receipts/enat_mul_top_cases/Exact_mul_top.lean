import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem mul_top : ∀ {m : ENat}, m ≠ ((0 : Nat) : ENat) → emul m ⊤ = (⊤ : ENat) := by
  intro m hm
  have c := Replay.arithmetic (code m) (code (emul m ⊤)) (mulTopZero m) (mulTopNonzero m)
  exact (topIff _).mp (c.1.mpr (fun e => hm (injectCode e)))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.mul_top
