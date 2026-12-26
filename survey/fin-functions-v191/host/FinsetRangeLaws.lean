import FinNatRangeFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinNatRangeFold
namespace Peanlib.FinsetRangeLaws
universe u
set_option maxHeartbeats 0

def prodRangeCF {M:Type u}[CommMonoid M](f:Nat→M)(n:Nat) : M := ((List.range n).map f).foldr (·*·) 1
def sumRangeCF {M:Type u}[AddCommMonoid M](f:Nat→M)(n:Nat) : M := ((List.range n).map f).foldr (·+·) 0

section Multiplicative
variable {M:Type u}[CommMonoid M]
theorem exact_prod_range_succ (f:Nat→M)(n:Nat) : prodRangeCF f (n+1)=prodRangeCF f n*f n :=
  (exact_prod_range f).trans ((prodLast (fun i:Fin (n+1)=>f i.val)).trans (congrArg (·*f n) (exact_prod_range f).symm))
theorem exact_prod_range_succ_comm (f:Nat→M)(n:Nat) : prodRangeCF f (n+1)=f n*prodRangeCF f n :=
  (exact_prod_range_succ f n).trans (mul_comm _ _)
theorem exact_prod_range_succ' (f:Nat→M)(n:Nat) : prodRangeCF f (n+1)=prodRangeCF (fun k=>f (k+1)) n*f 0 :=
  (exact_prod_range f).trans ((prodSucc (fun i:Fin (n+1)=>f i.val)).trans ((congrArg (f 0*·) (exact_prod_range (fun k=>f (k+1))).symm).trans (mul_comm _ _)))
theorem exact_prod_range_add (f:Nat→M)(n m:Nat) : prodRangeCF f (n+m)=prodRangeCF f n*prodRangeCF (fun k=>f (n+k)) m := by
  induction m with
  | zero=>exact (mul_one _).symm
  | succ m ih=>
    rw [Nat.add_succ,exact_prod_range_succ f (n+m),ih,exact_prod_range_succ (fun k=>f (n+k)) m,mul_assoc]
theorem exact_prod_range_one (f:Nat→M) : prodRangeCF f 1=f 0 := (exact_prod_range_succ f 0).trans (one_mul _)
theorem exact_prod_range_induction (f s:Nat→M)(base:s 0=1)(n:Nat)(step:∀ k<n,s (k+1)=s k*f k) : prodRangeCF f n=s n := by
  induction n with
  | zero=>exact base.symm
  | succ n ih=>
    exact (exact_prod_range_succ f n).trans ((congrArg (·*f n) (ih (fun k hk=>step k (Nat.lt_succ_of_lt hk)))).trans (step n (Nat.lt_succ_self n)).symm)
theorem exact_eventually_constant_prod {u:Nat→M}{N:Nat}(hu:∀ n≥N,u n=1){n:Nat}(hn:N≤n) : prodRangeCF u n=prodRangeCF u N := by
  obtain ⟨k,e⟩:=Nat.le.dest hn
  have aux:∀ k,prodRangeCF u (N+k)=prodRangeCF u N:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [Nat.add_succ,exact_prod_range_succ u (N+k),ih,hu _ (Nat.le_add_right _ _),mul_one]
  exact e ▸ aux k
end Multiplicative
section Additive
variable {M:Type u}[AddCommMonoid M]
theorem exact_sum_range_succ (f:Nat→M)(n:Nat) : sumRangeCF f (n+1)=sumRangeCF f n+f n :=
  (exact_sum_range f).trans ((sumLast (fun i:Fin (n+1)=>f i.val)).trans (congrArg (·+f n) (exact_sum_range f).symm))
theorem exact_sum_range_succ_comm (f:Nat→M)(n:Nat) : sumRangeCF f (n+1)=f n+sumRangeCF f n :=
  (exact_sum_range_succ f n).trans (add_comm _ _)
theorem exact_sum_range_succ' (f:Nat→M)(n:Nat) : sumRangeCF f (n+1)=sumRangeCF (fun k=>f (k+1)) n+f 0 :=
  (exact_sum_range f).trans ((sumSucc (fun i:Fin (n+1)=>f i.val)).trans ((congrArg (f 0+·) (exact_sum_range (fun k=>f (k+1))).symm).trans (add_comm _ _)))
theorem exact_sum_range_add (f:Nat→M)(n m:Nat) : sumRangeCF f (n+m)=sumRangeCF f n+sumRangeCF (fun k=>f (n+k)) m := by
  induction m with
  | zero=>exact (add_zero _).symm
  | succ m ih=>
    rw [Nat.add_succ,exact_sum_range_succ f (n+m),ih,exact_sum_range_succ (fun k=>f (n+k)) m,add_assoc]
theorem exact_sum_range_one (f:Nat→M) : sumRangeCF f 1=f 0 := (exact_sum_range_succ f 0).trans (zero_add _)
theorem exact_sum_range_induction (f s:Nat→M)(base:s 0=0)(n:Nat)(step:∀ k<n,s (k+1)=s k+f k) : sumRangeCF f n=s n := by
  induction n with
  | zero=>exact base.symm
  | succ n ih=>
    exact (exact_sum_range_succ f n).trans ((congrArg (·+f n) (ih (fun k hk=>step k (Nat.lt_succ_of_lt hk)))).trans (step n (Nat.lt_succ_self n)).symm)
theorem exact_eventually_constant_sum {u:Nat→M}{N:Nat}(hu:∀ n≥N,u n=0){n:Nat}(hn:N≤n) : sumRangeCF u n=sumRangeCF u N := by
  obtain ⟨k,e⟩:=Nat.le.dest hn
  have aux:∀ k,sumRangeCF u (N+k)=sumRangeCF u N:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [Nat.add_succ,exact_sum_range_succ u (N+k),ih,hu _ (Nat.le_add_right _ _),add_zero]
  exact e ▸ aux k
end Additive
end Peanlib.FinsetRangeLaws
#print axioms Peanlib.FinsetRangeLaws.exact_prod_range_succ
#print axioms Peanlib.FinsetRangeLaws.exact_sum_range_succ
#print axioms Peanlib.FinsetRangeLaws.exact_prod_range_induction
#print axioms Peanlib.FinsetRangeLaws.exact_sum_range_induction
#print axioms Peanlib.FinsetRangeLaws.exact_eventually_constant_prod
#print axioms Peanlib.FinsetRangeLaws.exact_eventually_constant_sum
