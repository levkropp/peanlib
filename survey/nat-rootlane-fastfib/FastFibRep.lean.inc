namespace Peanlib.FastFibView
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def FastRep (n : Nat) (p : Nat × Nat) : Prop := nPair (nFib n p.1) (nFib n.succ p.2)

theorem powSq (n : Nat) : Nat.pow n 2=n*n := by change 1*n*n=n*n;rw [Nat.one_mul]

theorem stepRep (n : Nat) (p : Nat × Nat) (b : Bool) (H : FastRep n p) : FastRep (Nat.bit b n) (fastStep b p) := by
  have hx : nFib n p.1 := fun no=>H (fun h _=>h no)
  have hy : nFib n.succ p.2 := fun no=>H (fun _ h=>h no)
  let r := 2*p.2-p.1
  have cert := Replay.exportedNegative n p.1 p.2 r hx hy ((nsubIff _ _ _).mpr rfl)
  have even : nFib (2*n) (p.1*r) := fun no=>cert (fun h _=>h no)
  have odd : nFib (2*n).succ (p.2*p.2+p.1*p.1) := fun no=>cert (fun _ rest=>rest (fun h _=>h no))
  have next : nFib (2*n).succ.succ (p.2*(2*p.1+p.2)) := fun no=>cert (fun _ rest=>rest (fun _ h=>h no))
  cases b with
  | false =>
    change nPair (nFib (2*n) (p.1*r)) (nFib (2*n).succ (Nat.pow p.2 2+Nat.pow p.1 2))
    rw [powSq p.2,powSq p.1]
    exact fun no=>no even odd
  | true =>
    change nPair (nFib (2*n).succ (Nat.pow p.2 2+Nat.pow p.1 2)) (nFib (2*n).succ.succ (p.2*(2*p.1+p.2)))
    rw [powSq p.2,powSq p.1]
    exact fun no=>no odd next

theorem fastGoRep (fuel n : Nat) (h : bitMeasure n<fuel) :
    FastRep n (WellFounded.Nat.fix.go bitMeasure cleanFastStep fuel n h) := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    by_cases H : n=0
    · subst n
      change FastRep 0 (0,1)
      exact fun no=>no ((nFibIff Peanlib.Checked.fib_total.exportedNegative 0 0).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative 1 1).mpr rfl)
    · change FastRep n (if hn : n=0 then (0,1) else fastStep (cleanBodd n) (WellFounded.Nat.fix.go bitMeasure cleanFastStep fuel (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n hn) (Nat.le_of_lt_succ h))))
      rw [dif_neg H]
      have rep := stepRep (n>>>1) _ (cleanBodd n) (ih (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n H) (Nat.le_of_lt_succ h)))
      have E : Nat.bit (cleanBodd n) (n>>>1)=n := by
        rw [codeBit,codeBodd]
        change 2*(n/2)+n%2=n
        exact Peanlib.Compare.splitNat (Nat.succ_pos 1) n
      rw [E] at rep
      exact rep

theorem fastRep (n : Nat) : FastRep n (cleanFastAux n) := fastGoRep _ _ _

theorem repPairEq (n : Nat) (p q : Nat × Nat) (P : FastRep n p) (Q : FastRep n q) : p=q := by
  have p1 : nFib n p.1 := fun no=>P (fun h _=>h no)
  have p2 : nFib n.succ p.2 := fun no=>P (fun _ h=>h no)
  have q1 : nFib n q.1 := fun no=>Q (fun h _=>h no)
  have q2 : nFib n.succ q.2 := fun no=>Q (fun _ h=>h no)
  exact Prod.ext (((nFibIff Peanlib.Checked.fib_total.exportedNegative n _).mp p1).trans ((nFibIff Peanlib.Checked.fib_total.exportedNegative n _).mp q1).symm) (((nFibIff Peanlib.Checked.fib_total.exportedNegative n.succ _).mp p2).trans ((nFibIff Peanlib.Checked.fib_total.exportedNegative n.succ _).mp q2).symm)
end Peanlib.FastFibView
