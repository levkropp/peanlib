import Replay
import GraphHost
import Mathlib.Data.Nat.ModEq
namespace Peanlib.CloudNatModRefl
open Peanlib.Compare
theorem exact : ∀ {n:Nat}, Std.Refl (Nat.ModEq n) := fun {n}=> ⟨fun a=>(nModEqIff n a a).mp (Replay.exportedNegative n a)⟩
#print axioms exact
end Peanlib.CloudNatModRefl
