import GroupedPort
import Mathlib.Computability.RegularExpressions

namespace Peanlib.RegexPower
open Peanlib.FunctionIterate
universe u v
private abbrev cert := Replay.exportedNegative

-- The original syntax and original multiplication are retained.  PA's
-- iterate-right law is used to turn the syntactic natural power into a
-- finite trajectory, and the checked semiconjugacy theorem transports it.
def regexStep {α : Type u} (P : RegularExpression α) (Q : RegularExpression α) :=
  Q * P

theorem regexPowRun {α : Type u} (P : RegularExpression α) (n : Nat) :
    P ^ n = (regexStep P)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [itRightApply cert (regexStep P) n]
    change P ^ n * P = regexStep P ((regexStep P)^[n] 1)
    rw [← ih]
    rfl

theorem mapPow {α : Type u} {β : Type v} (f : α → β) (P : RegularExpression α) :
    ∀ n : Nat, RegularExpression.map f (P ^ n) = RegularExpression.map f P ^ n := by
  intro n
  rw [regexPowRun P n, regexPowRun (RegularExpression.map f P) n]
  have h : Function.Semiconj (RegularExpression.map f) (regexStep P)
      (regexStep (RegularExpression.map f P)) := fun Q => rfl
  exact itSemi cert h n 1

end Peanlib.RegexPower
