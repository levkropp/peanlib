import Replay
import CleanClasses
import GraphHost
import Mathlib.Algebra.Order.Group.Nat
namespace Peanlib.CloudNatOrderedAdd
open Peanlib.Compare Peanlib.CloudCleanNatClasses
theorem forward {a b:Nat} (h:a≤b) (c:Nat) : a+c≤b+c := Stable.take (fun no=>Replay.exportedNegative a b c (fun l _=>no ((nleIff _ _).mp (l ((nleIff _ _).mpr h)))))
theorem backward (a b c:Nat) (h:b+a≤c+a) : b≤c := Stable.take (fun no=>Replay.exportedNegative b c a (fun _ r=>no ((nleIff _ _).mp (r ((nleIff _ _).mpr h)))))
theorem exactMonoid : @IsOrderedAddMonoid Nat addComm Nat.instPreorder := {add_le_add_left := fun _ _ h c=>forward h c,add_le_add_right := fun a b h c=>by change Nat.le (Nat.add c a) (Nat.add c b); rw [show Nat.add c a=Nat.add a c from Nat.add_comm c a,show Nat.add c b=Nat.add b c from Nat.add_comm c b]; exact forward h c}
theorem exactCancel : @IsOrderedCancelAddMonoid Nat addComm Nat.instPreorder := {toIsOrderedAddMonoid := exactMonoid,le_of_add_le_add_left := fun a b c h=>by change Nat.le (Nat.add a b) (Nat.add a c) at h; rw [show Nat.add a b=Nat.add b a from Nat.add_comm a b,show Nat.add a c=Nat.add c a from Nat.add_comm a c] at h; exact backward a b c h,le_of_add_le_add_right := backward}
#print axioms exactMonoid
#print axioms exactCancel
end Peanlib.CloudNatOrderedAdd
