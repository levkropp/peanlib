import FiniteExact
namespace Peanlib.DigitRecurrenceExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
theorem digits_zero (b:Nat) : cleanDigits b 0=[] := (digits_exact_eq_nil (b:=b) (n:=0)).mpr rfl
theorem digits_zero_zero : cleanDigits 0 0=[] := digits_zero 0
theorem digitsAux_zero (b:Nat) (h:2≤b) : cleanDigitsAux b h 0=[] := by
  cases b with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ b=>cases b with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
    | succ b=>exact digits_zero (b+2)
end Peanlib.DigitRecurrenceExact
#print axioms Peanlib.DigitRecurrenceExact.digits_zero
#print axioms Peanlib.DigitRecurrenceExact.digits_zero_zero
#print axioms Peanlib.DigitRecurrenceExact.digitsAux_zero
