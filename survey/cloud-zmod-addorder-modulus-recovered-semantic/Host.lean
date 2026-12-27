import Replay
import AddOrderBridge
namespace Peanlib.CloudZModOrderSemantic
open Peanlib.Compare Peanlib.RecoveredZModOrder
abbrev Raw := ∀ (a:Nat) {n:Nat}, n≠0→addOrderOf (a:ZMod n)=n/n.gcd a
abbrev Coded := ∀ n a g d:Nat, n≠0→NGcd n a g→nQuot n g d→OrdG n a d
theorem codedTarget : Coded := Replay.exportedNegative
theorem rawToCoded (h:Raw) : Coded := by
  intro n a g d hn hg hd
  have eg := (nGcdIff n a g).mp hg
  have ed := (ndivIff n g d).mp hd
  have ho : addOrderOf (a:ZMod n)=d := (h a hn).trans ((congrArg (fun z:Nat=>n/z) eg).symm.trans ed.symm)
  exact (ordIff n a d).mpr ((orderIff n a d).mp ho)
theorem codedToRaw (h:Coded) : Raw := by
  intro a n hn
  exact (orderIff n a (n/n.gcd a)).mpr ((ordIff n a (n/n.gcd a)).mp
    (h n a (n.gcd a) (n/n.gcd a) hn ((nGcdIff n a (n.gcd a)).mpr rfl) ((ndivIff n (n.gcd a) (n/n.gcd a)).mpr rfl)))
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : Raw := codedToRaw codedTarget
end Peanlib.CloudZModOrderSemantic
#print axioms Peanlib.CloudZModOrderSemantic.codedTarget
#print axioms Peanlib.CloudZModOrderSemantic.rawToCoded
#print axioms Peanlib.CloudZModOrderSemantic.codedToRaw
#print axioms Peanlib.CloudZModOrderSemantic.closedSemanticEquivalence
#print axioms Peanlib.CloudZModOrderSemantic.sourceProof
