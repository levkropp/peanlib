import Replay
import AddOrderBridge
namespace Peanlib.CloudZModOrderSemantic
open Peanlib.Compare Peanlib.RecoveredZModOrder
abbrev Raw := ∀ n:Nat, ringChar (ZMod n)=n
abbrev Coded := ∀ n p:Nat, ChG n p→p=n
theorem codedTarget : Coded := Replay.exportedNegative
theorem rawToCoded (h:Raw) : Coded := by
  intro n p hc
  have hch := (chIff n p).mp hc
  letI : CharP (ZMod n) p := ⟨fun k=>(ZMod.natCast_eq_zero_iff k n).trans (hch k).symm⟩
  exact (ringChar.eq (ZMod n) p).symm.trans (h n)
theorem codedToRaw (h:Coded) : Raw := by
  intro n
  apply h n (ringChar (ZMod n))
  apply (chIff _ _).mpr
  intro k
  exact (ringChar.spec (ZMod n) k).symm.trans (ZMod.natCast_eq_zero_iff k n)
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : Raw := codedToRaw codedTarget
end Peanlib.CloudZModOrderSemantic
#print axioms Peanlib.CloudZModOrderSemantic.codedTarget
#print axioms Peanlib.CloudZModOrderSemantic.rawToCoded
#print axioms Peanlib.CloudZModOrderSemantic.codedToRaw
#print axioms Peanlib.CloudZModOrderSemantic.closedSemanticEquivalence
#print axioms Peanlib.CloudZModOrderSemantic.sourceProof
