import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_pos : ∀ {n : ENat}, n ≠ ((0 : Nat) : ENat) → n ≠ (⊤ : ENat) → 0 < ENat.toNat n := by
  intro a h hn
  cases a using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe a =>
    exact (Replay.arithmetic a).mp (fun e => h (congrArg (fun n : Nat => (n : ENat)) e))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_pos
