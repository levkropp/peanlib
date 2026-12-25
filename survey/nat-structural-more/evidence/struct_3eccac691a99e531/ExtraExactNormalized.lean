import GraphBridge
import Mathlib.Data.Nat.Fib.Basic
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, ((fibNat ((2 * a0) + 1)) = ((Nat.pow (fibNat (a0 + 1)) 2) + (Nat.pow (fibNat a0) 2)))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
