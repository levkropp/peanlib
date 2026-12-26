import Replay
import GraphHost
import Mathlib.Data.Nat.GCD.Basic
namespace Peanlib.NatCoprimeRelation
open Peanlib.Compare
theorem exact : Std.Symm Nat.Coprime := by
  constructor
  intro a b h
  exact (nCoprimeIff b a).mp (Replay.exportedNegative a b ((nCoprimeIff a b).mpr h))
end Peanlib.NatCoprimeRelation
#print axioms Peanlib.NatCoprimeRelation.exact
