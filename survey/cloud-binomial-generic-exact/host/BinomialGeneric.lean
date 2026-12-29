import Mathlib.Data.Nat.Choose.Sum
import PeanlibPorts04
namespace Peanlib.BinomialGeneric
open Peanlib.Compare
universe u v w
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem appendAssoc {α : Type u} (l m r : List α) : (l++m)++r=l++(m++r) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih
theorem rangeLoop (n : Nat) (acc : List Nat) : List.range.loop n acc=List.range n++acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change List.range.loop n (n::acc)=List.range.loop n [n]++acc
    exact (ih (n::acc)).trans ((appendAssoc (List.range n) [n] acc).symm.trans (congrArg (·++acc) (ih [n]).symm))
theorem rangeSnoc (n : Nat) : List.range (n+1)=List.range n++[n] := rangeLoop n [n]
theorem mapAppend {α : Type u} {β : Type v} (f : α→β) (l r : List α) :
    (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih
theorem mapComp {α : Type u} {β : Type v} {γ : Type w} (f : α→β) (g : β→γ) (l : List α) :
    (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons _) ih
theorem rangeHead (n : Nat) : List.range (n+1)=0::(List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (rangeSnoc (n+1)).trans ((congrArg (·++[n+1]) ih).trans
      ((congrArg (List.cons 0) (mapAppend Nat.succ (List.range n) [n]).symm).trans (congrArg (fun t=>0::t.map Nat.succ) (rangeSnoc n).symm)))

variable {R : Type u} [Semiring R]
def sumRange (f : Nat → R) (n : Nat) : R := ((List.range n).map f).foldr (·+·) 0

theorem foldAppend (l r : List R) :
    (l++r).foldr (·+·) 0 = l.foldr (·+·) 0 + r.foldr (·+·) 0 := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons a l ih =>
    change a + (l++r).foldr (·+·) 0 = (a+l.foldr (·+·) 0)+r.foldr (·+·) 0
    rw [ih,add_assoc]
theorem sumSnoc (f : Nat→R) (n : Nat) : sumRange f (n+1)=sumRange f n+f n := by
  unfold sumRange
  rw [rangeSnoc,mapAppend,foldAppend]
  change _ + (f n+0) = _ + f n
  rw [add_zero]
theorem sumHead (f : Nat→R) (n : Nat) :
    sumRange f (n+1)=f 0+sumRange (fun i=>f (i+1)) n := by
  unfold sumRange
  rw [rangeHead]
  change f 0+(((List.range n).map Nat.succ).map f).foldr (·+·) 0 = _
  rw [mapComp]
theorem sumCongr (f g : Nat→R) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    sumRange f n=sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSnoc,sumSnoc,ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _))),h n (Nat.lt_succ_self _)]
theorem sumAdd (f g : Nat→R) (n : Nat) :
    sumRange (fun i=>f i+g i) n=sumRange f n+sumRange g n := by
  induction n with
  | zero => exact (zero_add _).symm
  | succ n ih =>
    rw [sumSnoc,sumSnoc,sumSnoc,ih]
    calc
      _ = sumRange f n + (sumRange g n + (f n + g n)) := add_assoc _ _ _
      _ = sumRange f n + ((sumRange g n + f n) + g n) := congrArg (_+·) (add_assoc _ _ _).symm
      _ = sumRange f n + ((f n + sumRange g n) + g n) := congrArg (fun z=>_+(z+g n)) (add_comm _ _)
      _ = sumRange f n + (f n + (sumRange g n + g n)) := congrArg (_+·) (add_assoc _ _ _)
      _ = _ := (add_assoc _ _ _).symm
theorem sumScale (a : R) (f : Nat→R) (n : Nat) :
    sumRange (fun i=>a*f i) n=a*sumRange f n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [sumSnoc,sumSnoc,ih,mul_add]

theorem castAddClean (m n : Nat) : ((m+n : Nat) : R) = (m:R)+(n:R) := by
  induction n with
  | zero => rw [Nat.add_zero,Nat.cast_zero,add_zero]
  | succ n ih => rw [Nat.add_succ,Nat.cast_succ,Nat.cast_succ,ih,add_assoc]
theorem powLeft (a : R) (n : Nat) : a^(n+1)=a*a^n := by
  induction n with
  | zero => rw [pow_succ,pow_zero,one_mul,mul_one]
  | succ n ih =>
    calc
      _ = a^(n+1)*a := pow_succ a (n+1)
      _ = (a*a^n)*a := congrArg (·*a) ih
      _ = a*(a^n*a) := mul_assoc _ _ _
      _ = _ := congrArg (a*·) (pow_succ a n).symm
theorem subStep (n i : Nat) (h : i<n) : n-i=(n-i.succ)+1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => rw [Nat.sub_zero,Nat.succ_sub_succ,Nat.sub_zero]
  | succ i ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      rw [Nat.succ_sub_succ,Nat.succ_sub_succ]
      exact ih n (Nat.lt_of_succ_lt_succ h)

def binTerm (x y : R) (n m : Nat) : R :=
  x ^ m * y ^ (n-m) * (chooseNat n m : R)
theorem yXPow {x y : R} (h : Commute x y) (i : Nat) : y*x^i=x^i*y := by
  induction i with
  | zero => rw [pow_zero,mul_one,one_mul]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,ih,mul_assoc,show y*x=x*y from h.eq.symm,←mul_assoc,mul_assoc]
theorem binFirst (x y : R) (n : Nat) : binTerm x y n 0=y^n := by
  unfold binTerm
  have hc : chooseNat n 0 = 1 := by cases n <;> rfl
  rw [hc,Nat.cast_one,pow_zero,Nat.sub_zero,one_mul,mul_one]
theorem binLast (x y : R) (n : Nat) : binTerm x y n n.succ=0 := by
  unfold binTerm
  rw [chooseEmpty (Nat.lt_succ_self _),Nat.cast_zero,mul_zero]

theorem binMiddle {x y : R} (h : Commute x y) (n i : Nat) (hi : i≤n) :
    binTerm x y n.succ i.succ = x*binTerm x y n i+y*binTerm x y n i.succ := by
  unfold binTerm
  rw [Peanlib.Checked.nat_choose_succ_succ.original n i,castAddClean,mul_add,Nat.succ_sub_succ]
  apply congrArg₂ (·+·)
  · rw [powLeft x,mul_assoc,mul_assoc,mul_assoc]
  · by_cases e : i=n
    · subst i
      rw [chooseEmpty (Nat.lt_succ_self _),Nat.cast_zero,mul_zero,mul_zero,mul_zero]
    · have lt : i<n := Nat.lt_of_le_of_ne hi e
      have ex : n-i=(n-i.succ)+1 := subStep n i lt
      rw [ex,powLeft y,←mul_assoc y,←mul_assoc y,yXPow h i.succ]
      rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]

theorem commuteBinomial {x y : R} (h : Commute x y) (n : Nat) :
    (x+y)^n = sumRange (binTerm x y n) (n+1) := by
  induction n with
  | zero =>
    rw [pow_zero,sumSnoc]
    change 1 = 0+binTerm x y 0 0
    rw [zero_add,binFirst,pow_zero]
  | succ n ih =>
    rw [sumHead (binTerm x y n.succ),binFirst]
    have middle := sumCongr (fun i=>binTerm x y n.succ (i+1)) (fun i=>x*binTerm x y n i+y*binTerm x y n (i+1)) (n+1)
      (fun i hi=>binMiddle h n i (Nat.le_of_lt_succ hi))
    rw [middle,sumAdd,sumScale,sumScale,powLeft,ih,add_mul]
    have hshift := sumHead (binTerm x y n) (n+1)
    rw [sumSnoc (binTerm x y n) (n+1),binLast,add_zero,binFirst] at hshift
    calc
      _ = x * sumRange (binTerm x y n) (n+1) + y *
          (y^n + sumRange (fun i => binTerm x y n (i+1)) (n+1)) :=
        congrArg (fun z => x * sumRange (binTerm x y n) (n+1)+y*z) hshift
      _ = x * sumRange (binTerm x y n) (n+1) +
          (y*y^n+y*sumRange (fun i => binTerm x y n (i+1)) (n+1)) := by rw [mul_add]
      _ = _ := by rw [powLeft y,←add_assoc,add_comm (x * sumRange (binTerm x y n) (n+1)) _,add_assoc]

theorem castRightNsmul (r : R) (n : Nat) : r*(n:R)=n • r := by
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero,zero_nsmul]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,ih,succ_nsmul]
theorem commuteBinomialAnti {x y : R} (h : Commute x y) (n : Nat) :
    (x+y)^n = ((List.Nat.antidiagonal n).map
      (fun p => chooseNat n p.1 • (x^p.1*y^p.2))).foldr (·+·) 0 := by
  rw [commuteBinomial h n]
  unfold List.Nat.antidiagonal
  rw [mapComp]
  change sumRange (binTerm x y n) (n+1) =
    sumRange (fun i => chooseNat n i • (x^i*y^(n-i))) (n+1)
  apply sumCongr
  intro i _
  exact castRightNsmul _ _

theorem binomial {S : Type u} [CommSemiring S] (x y : S) (n : Nat) :
    (x+y)^n = sumRange (binTerm x y n) (n+1) :=
  commuteBinomial (show Commute x y from mul_comm x y) n

end Peanlib.BinomialGeneric
#print axioms Peanlib.BinomialGeneric.commuteBinomial
#print axioms Peanlib.BinomialGeneric.commuteBinomialAnti
#print axioms Peanlib.BinomialGeneric.binomial
