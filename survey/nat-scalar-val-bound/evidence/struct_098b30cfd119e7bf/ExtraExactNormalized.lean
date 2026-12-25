import GraphBridge
import Mathlib.Data.Nat.Prime.Defs
open Peanlib.Compare
namespace Peanlib.StructuralExtra
theorem exact : (∀ a0 : Nat, (((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) < (a0 + 2))) := Peanlib.Structural.original
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
