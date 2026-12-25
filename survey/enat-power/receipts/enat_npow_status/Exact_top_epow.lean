import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem top_epow : ∀ {y : ENat}, y ≠ ((0 : Nat) : ENat) → epow (⊤ : ENat) y = (⊤ : ENat) := by
  intro y hy
  cases y using ENat.recTopCoe
  · have c := Replay.arithmetic (code ⊤) 1 (code (npow ⊤ 1))
      (powTopNonzero ⊤ 1) (powFinite ⊤ 1) (powZero ⊤ 1)
    exact (topIff _).mp (c.1.mpr ⟨rfl,Nat.noConfusion⟩)
  case coe n =>
    have c := Replay.arithmetic (code ⊤) n (code (npow ⊤ n))
      (powTopNonzero ⊤ n) (powFinite ⊤ n) (powZero ⊤ n)
    have hn : n ≠ 0 := fun e => hy (congrArg (fun a : Nat => (a : ENat)) e)
    exact (topIff _).mp (c.1.mpr ⟨rfl,hn⟩)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.top_epow
