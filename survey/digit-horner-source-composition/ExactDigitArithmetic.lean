import DigitCombinedSupport
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.DigitArithmeticExact
open Peanlib.ScopeListSum

theorem digit_sum_le (p n:Nat) : sumNat (cleanDigits p n)≤n := by
  cases p with
  | zero=>cases n with
    | zero=>exact Nat.le_refl 0
    | succ n=>exact Nat.le_refl (n+1)
  | succ p=>
    have h:=horner_exact_sum_bound (cleanDigits (p+1) n) (Nat.succ_le_succ (Nat.zero_le p))
    exact Nat.le_trans h (Nat.le_of_eq (digits_exact_inverse (p+1) n))

theorem ofDigits_cons {b hd:Nat} {tl : List Nat} : hornerNat b (hd::tl)=hd+b*hornerNat b tl := by
  have h:=horner_exact_append (b:=b) (l1:=[hd]) (l2:=tl)
  change hornerNat b (hd::tl)=hd+Nat.pow b 1*hornerNat b tl at h
  exact h.trans (congrArg (fun k=>hd+k*hornerNat b tl) ((show Nat.pow b 1=1*b from rfl).trans (Nat.one_mul b)))
end Peanlib.DigitArithmeticExact
#print axioms Peanlib.DigitArithmeticExact.digit_sum_le
#print axioms Peanlib.DigitArithmeticExact.ofDigits_cons
