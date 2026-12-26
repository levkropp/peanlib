import FiniteExact
namespace Peanlib.DigitRecurrenceExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
theorem stepCF {b : Nat} (hb:1<b) {n:Nat} (hn:0<n) : cleanDigits b n=n%b::cleanDigits b (n/b) := by
  have bp:=Nat.lt_trans (Nat.succ_pos 0) hb
  have e:n%b+b*(n/b)=n := (Nat.add_comm _ _).trans (splitNat bp n)
  have hxy:n%b≠0∨n/b≠0 := by
    by_cases h:n%b=0
    · refine .inr ?_
      intro q; rw [h,q,Nat.mul_zero] at e
      exact Nat.not_lt_zero _ (e ▸ hn)
    · exact .inl h
  exact (congrArg (cleanDigits b) e).symm.trans (digits_exact_add b hb (n%b) (n/b) (Nat.mod_lt n bp) hxy)
theorem digitsAux_def (b:Nat) (h:2≤b) (n:Nat) (w:0<n) : cleanDigitsAux b h n=n%b::cleanDigitsAux b h (n/b) := by
  cases b with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ b=>cases b with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
    | succ b=>exact stepCF h w
theorem digits_add_two_add_one (b n:Nat) : cleanDigits (b+2) (n+1)=((n+1)%(b+2))::cleanDigits (b+2) ((n+1)/(b+2)) :=
  stepCF (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))) (Nat.succ_pos n)
theorem digits_of_two_le_of_pos {n b:Nat} (hb:2≤b) (hn:0<n) : cleanDigits b n=n%b::cleanDigits b (n/b) := stepCF hb hn
theorem digits_def' : ∀ {b:Nat}, 1<b → ∀ {n:Nat}, 0<n → cleanDigits b n=n%b::cleanDigits b (n/b) := stepCF
theorem digits_eq_cons_digits_div {b n:Nat} (h:1<b) (w:n≠0) : cleanDigits b n=n%b::cleanDigits b (n/b) := stepCF h (Nat.pos_of_ne_zero w)
end Peanlib.DigitRecurrenceExact
#print axioms Peanlib.DigitRecurrenceExact.stepCF
#print axioms Peanlib.DigitRecurrenceExact.digitsAux_def
#print axioms Peanlib.DigitRecurrenceExact.digits_add_two_add_one
#print axioms Peanlib.DigitRecurrenceExact.digits_of_two_le_of_pos
#print axioms Peanlib.DigitRecurrenceExact.digits_def'
#print axioms Peanlib.DigitRecurrenceExact.digits_eq_cons_digits_div
