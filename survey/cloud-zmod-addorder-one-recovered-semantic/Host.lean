import Replay
import AddOrderBridge
namespace Peanlib.CloudZModOrderSemantic
open Peanlib.Compare Peanlib.RecoveredZModOrder
abbrev Raw := ∀ n:Nat, addOrderOf (1:ZMod n)=n
abbrev Coded := ∀ n:Nat, OrdG n 1 n
theorem codedTarget : Coded := Replay.exportedNegative
theorem rawToCoded (h:Raw) : Coded := by
  intro n
  have ho : addOrderOf ((1:Nat):ZMod n)=n := by simpa only [Nat.cast_one] using h n
  exact (ordIff n 1 n).mpr ((orderIff n 1 n).mp ho)
theorem codedToRaw (h:Coded) : Raw := by
  intro n
  have ho := (orderIff n 1 n).mpr ((ordIff n 1 n).mp (h n))
  simpa only [Nat.cast_one] using ho
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : Raw := codedToRaw codedTarget
end Peanlib.CloudZModOrderSemantic
#print axioms Peanlib.CloudZModOrderSemantic.codedTarget
#print axioms Peanlib.CloudZModOrderSemantic.rawToCoded
#print axioms Peanlib.CloudZModOrderSemantic.codedToRaw
#print axioms Peanlib.CloudZModOrderSemantic.closedSemanticEquivalence
#print axioms Peanlib.CloudZModOrderSemantic.sourceProof
