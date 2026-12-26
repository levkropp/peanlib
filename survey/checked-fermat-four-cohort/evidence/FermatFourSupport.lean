import Mathlib.NumberTheory.FLT.Four
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatFour
abbrev nsq (a : Nat) : Nat := a*a
abbrev nq (a : Nat) : Nat := nsq (nsq a)
private theorem cleanMulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem natSquare (a : Nat) : Nat.pow a 2 = nsq a := by
  change (1*a)*a=a*a
  exact congrArg (·*a) (Nat.one_mul a)
theorem natFourth (a : Nat) : Nat.pow a 4 = nq a := by
  change (((1*a)*a)*a)*a=(a*a)*(a*a)
  exact (congrArg (fun x : Nat => x*a*a*a) (Nat.one_mul a)).trans (cleanMulAssoc (a*a) a a)
theorem intSquare (x : Int) : Int.pow x 2 = Int.ofNat (nsq x.natAbs) := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (natSquare n)
  | negSucc n => exact congrArg Int.ofNat (natSquare n.succ)
theorem intFourth (x : Int) : Int.pow x 4 = Int.ofNat (nq x.natAbs) := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (natFourth n)
  | negSucc n => exact congrArg Int.ofNat (natFourth n.succ)
theorem absNonzero (x : Int) (h : x≠0) : x.natAbs≠0 := by
  cases x with
  | ofNat n =>
    intro e
    exact h (congrArg Int.ofNat e)
  | negSucc n => exact Nat.noConfusion
theorem signedEqTranslate (a b c : Int)
    (h : Int.add (Int.pow a 4) (Int.pow b 4)=Int.pow c 2) :
    nq a.natAbs+nq b.natAbs=nsq c.natAbs := by
  have e1 : Int.add (Int.pow a 4) (Int.pow b 4) = Int.ofNat (nq a.natAbs+nq b.natAbs) :=
    (congrArg (fun x => Int.add x (Int.pow b 4)) (intFourth a)).trans (congrArg (Int.add (Int.ofNat (nq a.natAbs))) (intFourth b))
  exact Int.ofNat.inj (e1.symm.trans (h.trans (intSquare c)))
end Peanlib.FermatFour
#print axioms Peanlib.FermatFour.natSquare
#print axioms Peanlib.FermatFour.natFourth
#print axioms Peanlib.FermatFour.intSquare
#print axioms Peanlib.FermatFour.intFourth
#print axioms Peanlib.FermatFour.absNonzero
#print axioms Peanlib.FermatFour.signedEqTranslate
