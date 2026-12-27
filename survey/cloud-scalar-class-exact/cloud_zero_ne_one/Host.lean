import Replay
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic
namespace Peanlib.CloudNontrivial
theorem exactNat : Nontrivial Nat := ⟨⟨0,1,Replay.exportedNegative⟩⟩
theorem exactInt : Nontrivial Int := ⟨⟨0,1,fun h=>Replay.exportedNegative (congrArg Int.toNat h)⟩⟩
#print axioms exactNat
#print axioms exactInt
end Peanlib.CloudNontrivial
