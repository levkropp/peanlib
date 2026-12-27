import Replay
import GraphHost
import Mathlib.NumberTheory.PellMatiyasevic
namespace Peanlib.PellSpecialNonsq
open Peanlib.Compare
theorem graph : ∀ a d:Nat,nle 2 a → a*a=d+1 →∀ n:Nat,d≠n*n := Replay.exportedNegative
theorem exact {a:Nat}(a1:1<a) : Zsqrtd.Nonsquare (a*a-1) := by
 refine ⟨?_⟩
 intro n h
 have ha:1≤a := Nat.le_of_lt a1
 have hprod:1≤a*a := Nat.mul_le_mul ha ha
 have e:a*a=(a*a-1)+1 := (Peanlib.Compare.addSub hprod).symm.trans (Nat.add_comm 1 (a*a-1))
 exact graph a (a*a-1) ((nleIff 2 a).mpr a1) e n h
end Peanlib.PellSpecialNonsq
#print axioms Peanlib.PellSpecialNonsq.graph
#print axioms Peanlib.PellSpecialNonsq.exact
