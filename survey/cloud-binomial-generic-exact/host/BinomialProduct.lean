import BinomialWeighted
namespace Peanlib.BinomialWeighted
open Peanlib.Compare Peanlib.BinomialGeneric
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {M : Type u} [CommMonoid M]

def prodW (f : Nat→M) (n : Nat) : M := ((List.range n).map f).foldr (·*·) 1
theorem prodAppendW (l r : List M) :
    (l++r).foldr (·*·) 1 = l.foldr (·*·) 1 * r.foldr (·*·) 1 := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons a l ih =>
    change a * (l++r).foldr (·*·) 1 = (a*l.foldr (·*·) 1)*r.foldr (·*·) 1
    rw [ih,mul_assoc]
theorem prodSnocW (f : Nat→M) (n : Nat) : prodW f (n+1)=prodW f n*f n := by
  unfold prodW
  rw [rangeSnoc,mapAppend,prodAppendW]
  change _ * (f n*1) = _ * f n
  rw [mul_one]
theorem prodHeadW (f : Nat→M) (n : Nat) :
    prodW f (n+1)=f 0*prodW (fun i=>f (i+1)) n := by
  unfold prodW
  rw [rangeHead]
  change f 0*(((List.range n).map Nat.succ).map f).foldr (·*·) 1 = _
  rw [mapComp]
theorem prodCongrW (f g : Nat→M) (n : Nat) (h : ∀ i, i<n→f i=g i) : prodW f n=prodW g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodSnocW,prodSnocW,ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _))),h n (Nat.lt_succ_self _)]
theorem prodMulW (f g : Nat→M) (n : Nat) :
    prodW (fun i=>f i*g i) n=prodW f n*prodW g n := by
  induction n with
  | zero => exact (one_mul _).symm
  | succ n ih =>
    rw [prodSnocW,prodSnocW,prodSnocW,ih]
    calc
      _ = prodW f n * (prodW g n * (f n * g n)) := mul_assoc _ _ _
      _ = prodW f n * ((prodW g n * f n) * g n) := congrArg (_*·) (mul_assoc _ _ _).symm
      _ = prodW f n * ((f n * prodW g n) * g n) := congrArg (fun z=>_*(z*g n)) (mul_comm _ _)
      _ = prodW f n * (f n * (prodW g n * g n)) := congrArg (_*·) (mul_assoc _ _ _)
      _ = _ := (mul_assoc _ _ _).symm
theorem powAddW (a : M) (n m : Nat) : a^(n+m)=a^n*a^m := by
  induction m with
  | zero => rw [Nat.add_zero,pow_zero,mul_one]
  | succ m ih => rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]

theorem weightedProd (f : Nat→Nat→M) (n : Nat) :
    prodW (fun i => f i (n+1-i)^chooseNat (n+1) i) (n+2) =
    prodW (fun i => f i (n+1-i)^chooseNat n i) (n+1) *
    prodW (fun i => f (i+1) (n-i)^chooseNat n i) (n+1) := by
  let a := fun i => f i (n+1-i)^chooseNat n i
  let c := fun i => f (i+1) (n-i)^chooseNat n i
  have e : prodW (fun i=>a (i+1)) (n+1) * a 0 = prodW a (n+1) := by
    have h := prodHeadW a (n+1)
    rw [prodSnocW a (n+1)] at h
    have hz : a (n+1)=1 := by unfold a; rw [chooseEmpty (Nat.lt_succ_self _),pow_zero]
    rw [hz,mul_one] at h
    exact (mul_comm _ _).trans h.symm
  rw [prodHeadW]
  have h0 : f 0 (n+1-0)^chooseNat (n+1) 0=a 0 := by unfold a; rw [chooseZero,chooseZero]
  rw [h0]
  have mid := prodCongrW (fun i => f (i+1) (n+1-(i+1))^chooseNat (n+1) (i+1))
    (fun i => c i * a (i+1)) (n+1) (fun i _ => by
      unfold c a
      rw [Peanlib.Checked.nat_choose_succ_succ.original n i,powAddW,Nat.succ_sub_succ])
  rw [mid,prodMulW]
  change a 0*(prodW c (n+1)*prodW (fun i=>a (i+1)) (n+1)) = prodW a (n+1)*prodW c (n+1)
  rw [←e]
  calc
    _ = a 0*(prodW (fun i=>a (i+1)) (n+1)*prodW c (n+1)) := congrArg (_*·) (mul_comm _ _)
    _ = (a 0*prodW (fun i=>a (i+1)) (n+1))*prodW c (n+1) := (mul_assoc _ _ _).symm
    _ = _ := congrArg (·*prodW c (n+1)) (mul_comm _ _)

def prodAntiW (f : Nat→Nat→M) (n : Nat) : M :=
  ((List.Nat.antidiagonal n).map (fun p => f p.1 p.2)).foldr (·*·) 1
theorem prodAntiRange (f : Nat→Nat→M) (n : Nat) :
    prodAntiW f n = prodW (fun i => f i (n-i)) (n+1) := by
  unfold prodAntiW List.Nat.antidiagonal prodW
  rw [mapComp]
theorem weightedProdAnti (f : Nat→Nat→M) (n : Nat) :
    prodAntiW (fun i j => f i j ^ chooseNat (n+1) i) (n+1) =
    prodAntiW (fun i j => f i (j+1)^chooseNat n i) n *
    prodAntiW (fun i j => f (i+1) j^chooseNat n j) n := by
  rw [prodAntiRange,prodAntiRange,prodAntiRange]
  apply (weightedProd f n).trans
  apply congrArg₂ (·*·)
  · apply prodCongrW
    intro i hi
    have hs := subStep (n+1) i hi
    rw [Nat.succ_sub_succ] at hs
    exact congrArg (fun j => f i j^chooseNat n i) hs
  · apply prodCongrW
    intro i hi
    exact congrArg (fun c : Nat => f (i+1) (n-i)^c) (chooseSymmClean n i (Nat.le_of_lt_succ hi))

end Peanlib.BinomialWeighted
#print axioms Peanlib.BinomialWeighted.weightedProd
#print axioms Peanlib.BinomialWeighted.weightedProdAnti
