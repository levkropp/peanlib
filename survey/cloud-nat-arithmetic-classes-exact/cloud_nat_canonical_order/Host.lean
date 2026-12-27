import Replay
import GraphHost
import Mathlib.Algebra.Order.Group.Nat
namespace Peanlib.CloudNatCanonicalOrder
open Peanlib.Compare
theorem addLE (a b:Nat) : a≤a+b := Stable.take (fun no=>Replay.exportedNegative a b (fun l _=>no ((nleIff _ _).mp l)))
theorem existsAdd {a b:Nat} (h:a≤b) : ∃ c:Nat,b=a+c := by
 have hle : nle a b := (nleIff _ _).mpr h
 have hs : nle a b := fun no => Replay.exportedNegative a b (fun _ r=>r hle (fun c eq=>no c eq.symm))
 obtain ⟨c,hc⟩ := Nat.le.dest ((nleIff _ _).mp hs)
 exact ⟨c,hc.symm⟩
theorem exact : CanonicallyOrderedAdd Nat where
 le_add_self a b := by rw [Nat.add_comm b a]; exact addLE a b
 le_self_add := addLE
 exists_add_of_le := existsAdd
#print axioms exact
end Peanlib.CloudNatCanonicalOrder
