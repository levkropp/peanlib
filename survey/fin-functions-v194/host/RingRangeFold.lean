import FinsetRangeLaws
import Mathlib.Algebra.BigOperators.Ring.Finset
open Peanlib.FinsetRangeLaws
namespace Peanlib.RingRangeFold
universe u
set_option maxHeartbeats 0

theorem exact_sum_range_succ_mul_sum_range_succ {R:Type u}[NonUnitalNonAssocSemiring R](m n:Nat)(f g:Nat→R) : sumRangeCF f (m+1)*sumRangeCF g (n+1) = sumRangeCF f m*sumRangeCF g n + f m*sumRangeCF g n + sumRangeCF f m*g n + f m*g n := by
  rw [exact_sum_range_succ f m,exact_sum_range_succ g n,mul_add,add_mul,add_mul,←add_assoc]

theorem castAddCF {R:Type u}[Semiring R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (AddMonoidWithOne.natCast_succ (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (AddMonoidWithOne.natCast_succ b).symm)))
theorem castMulCF {R:Type u}[Semiring R](a b:Nat) : ((a*b:Nat):R)=(a:R)*(b:R) := by
  induction b with
  | zero=>exact (Nat.cast_zero).trans ((mul_zero (a:R)).symm.trans (congrArg ((a:R)*·) Nat.cast_zero.symm))
  | succ b ih=>exact (congrArg (fun z:Nat=>(z:R)) (Nat.mul_succ a b)).trans ((castAddCF (a*b) a).trans ((congrArg (·+(a:R)) ih).trans ((congrArg ((a:R)*(b:R)+·) (mul_one (a:R)).symm).trans ((mul_add _ _ _).symm.trans (congrArg ((a:R)*·) (AddMonoidWithOne.natCast_succ b).symm)))))
theorem subAddCF (n i:Nat)(h:i≤n) : (n-i)+i=n := by
  induction i generalizing n with
  | zero=>rfl
  | succ i ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero i h)
    | succ n=>rw [Nat.succ_sub_succ_eq_sub];exact congrArg Nat.succ (ih n (Nat.le_of_succ_le_succ h))

theorem castSubCF {R:Type u}[Ring R](n i:Nat)(h:i≤n) : ((n-i:Nat):R)=(n:R)-(i:R) := by
  have e : (n-i)+i=n := subAddCF n i h
  have e' : ((n-i:Nat):R)+(i:R)=(n:R) := (castAddCF (n-i) i).symm.trans (congrArg (fun j:Nat=>(j:R)) e)
  exact (add_sub_cancel_right ((n-i:Nat):R) (i:R)).symm.trans (congrArg (·-(i:R)) e')

theorem rangeZeroCF {R:Type u}[CommRing R](f:Nat→R)(n k:Nat)(h:n<k)(hz:f n=0):prodRangeCF f k=0 := by
  induction k with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih=>
    rw [exact_prod_range_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hk=>rw [ih hk,zero_mul]
    | inr e=>rw [←e,hz,mul_zero]

def natProdCF (f:Nat→Nat)(k:Nat) : Nat := ((List.range k).map f).foldr Nat.mul 1

theorem natMulAssocCF (a b c:Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero=>rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih=>rw [Nat.mul_succ (a*b) c,Nat.mul_succ b c,Nat.mul_add,ih]

theorem natFoldSnocCF (l:List Nat)(x:Nat) : (l++[x]).foldr Nat.mul 1=(l.foldr Nat.mul 1)*x := by
  induction l with
  | nil=>exact (Nat.mul_one _).trans (Nat.one_mul _).symm
  | cons a l ih=>exact (congrArg (a*·) ih).trans (natMulAssocCF _ _ _).symm

theorem natProdSuccCF (f:Nat→Nat)(k:Nat):natProdCF f (k+1)=natProdCF f k*f k := by
  unfold natProdCF
  rw [Peanlib.FinNatRangeFold.rangeSuccCF,Peanlib.FinNatRangeFold.mapAppendCF]
  exact natFoldSnocCF _ _

theorem rangeNatZeroCF (f:Nat→Nat)(n k:Nat)(h:n<k)(hz:f n=0):natProdCF f k=0 := by
  induction k with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih=>
    rw [natProdSuccCF]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hk=>rw [ih hk,Nat.zero_mul]
    | inr e=>rw [←e,hz,Nat.mul_zero]

theorem exact_prod_range_natCast_sub {R:Type u}[CommRing R](n k:Nat) : prodRangeCF (fun i=>(n:R)-(i:R)) k=((natProdCF (fun i=>n-i) k:Nat):R) := by
  induction k with
  | zero=>exact Nat.cast_one.symm
  | succ k ih=>
    cases Nat.lt_or_ge k n with
    | inl h=>
      rw [exact_prod_range_succ,natProdSuccCF,ih,castMulCF,castSubCF n k (Nat.le_of_lt h)]
    | inr h=>
      have hn : n<k+1 := Nat.lt_succ_of_le h
      rw [rangeZeroCF _ n (k+1) hn (sub_self (n:R)),rangeNatZeroCF _ n (k+1) hn (Nat.sub_self n),Nat.cast_zero]
end Peanlib.RingRangeFold
#print axioms Peanlib.RingRangeFold.exact_sum_range_succ_mul_sum_range_succ
#print axioms Peanlib.RingRangeFold.exact_prod_range_natCast_sub
#print axioms Peanlib.RingRangeFold.castSubCF
#print axioms Peanlib.RingRangeFold.rangeZeroCF
#print axioms Nat.succ_sub_succ_eq_sub
#print axioms Peanlib.RingRangeFold.rangeNatZeroCF
#print axioms Peanlib.RingRangeFold.natProdSuccCF
#print axioms Peanlib.RingRangeFold.subAddCF
