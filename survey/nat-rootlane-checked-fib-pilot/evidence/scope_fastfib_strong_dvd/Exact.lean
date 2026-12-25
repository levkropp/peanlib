import GraphBridge
import Mathlib.Data.Nat.Fib.Basic
namespace Peanlib.FastFibExact
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactStrong : ∀ m n : Nat, Nat.gcd (Peanlib.Compare.fibNat m) (Peanlib.Compare.fibNat n)=Peanlib.Compare.fibNat (Nat.gcd m n) := by
  intro m n
  let a := fibNat m
  let b := fibNat n
  let g := Nat.gcd m n
  let z := fibNat g
  let h := Nat.gcd a b
  exact Replay.exportedNegative m n a b g z h ((nFibIff Peanlib.Checked.fib_total.exportedNegative m a).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative n b).mpr rfl) ((nGcdIff m n g).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative g z).mpr rfl) ((nGcdIff a b h).mpr rfl)
end Peanlib.FastFibExact
#print axioms Peanlib.FastFibExact.exactStrong
