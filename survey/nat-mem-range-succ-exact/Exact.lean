import Replay
import GraphHost
import Mathlib.Data.Set.Image
namespace Peanlib.NatSuccRange
open Peanlib.Compare
theorem exact : ∀ i : Nat, (∃ m : Nat, Nat.succ m=i) ↔ 0<i := by
  intro i
  constructor
  · intro h
    apply (nltIff 0 i).mp
    intro deny
    exact Replay.exportedNegative i (fun f _ => f (fun reject => Exists.elim h reject) deny)
  · intro hi
    have coded : (∀ m : Nat, Nat.succ m=i → False) → False :=
      fun deny => Replay.exportedNegative i (fun _ g => g ((nltIff 0 i).mpr hi) deny)
    cases i with
    | zero=>exact False.elim (coded (fun _ h=>Nat.noConfusion h))
    | succ i=>exact ⟨i,rfl⟩
end Peanlib.NatSuccRange
#print axioms Peanlib.NatSuccRange.exact
