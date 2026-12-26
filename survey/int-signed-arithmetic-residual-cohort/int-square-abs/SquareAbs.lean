import Replay
import Mathlib.Data.Int.Init
namespace Peanlib.IntSquareAbs
set_option linter.auxLemma false

theorem square_eq_iff (a b : Nat) : a=b ↔ a*a=b*b := by
  have H := Replay.exportedNegative a b
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun f _ => no (f h))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f => no (f h))

theorem natPowTwo (a : Nat) : Nat.pow a 2 = Nat.mul a a :=
  congrArg (fun x => Nat.mul x a) (Nat.one_mul a)

theorem absSquare (a : Int) : Int.pow a 2 = Int.ofNat (Nat.mul a.natAbs a.natAbs) := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (natPowTwo n)
  | negSucc n => exact congrArg Int.ofNat (natPowTwo n.succ)

theorem sameAbsSquare {a b : Int} (h : a.natAbs=b.natAbs) : Int.pow a 2=Int.pow b 2 :=
  (absSquare a).trans ((congrArg Int.ofNat ((square_eq_iff _ _).mp h)).trans (absSquare b).symm)

theorem natAbs_sq (a : Int) : Int.pow (Int.ofNat a.natAbs) 2=Int.pow a 2 :=
  sameAbsSquare rfl
end Peanlib.IntSquareAbs
#print axioms Peanlib.IntSquareAbs.sameAbsSquare
#print axioms Peanlib.IntSquareAbs.natAbs_sq
