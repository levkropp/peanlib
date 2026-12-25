import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem epow_top : ∀ {x : ENat}, ((1 : Nat) : ENat) < x → epow x (⊤ : ENat) = (⊤ : ENat) := by
  intro x hx
  cases x using ENat.recTopCoe
  · rfl
  case coe n =>
    have h := Replay.arithmetic n ((castLT 1 n).mp hx)
    have hn0 : (n : ENat) ≠ ((0 : Nat) : ENat) := fun e => h.1 (Nat.succ.inj (congrArg code e))
    have hn1 : (n : ENat) ≠ ((1 : Nat) : ENat) := fun e => h.2 (Nat.succ.inj (congrArg code e))
    letI : DecidableEq ENat := WithTop.decidableEq (α := Nat)
    exact (if_neg hn0).trans (if_neg hn1)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.epow_top
