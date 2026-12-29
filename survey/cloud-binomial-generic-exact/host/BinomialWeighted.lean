import BinomialGeneric
namespace Peanlib.BinomialWeighted
open Peanlib.Compare Peanlib.BinomialGeneric
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem chooseZero (n:Nat) : chooseNat n 0 = 1 := by cases n <;> rfl

theorem chooseSymmClean (n i : Nat) (hi : i≤n) : chooseNat n i = chooseNat n (n-i) := by
  induction n generalizing i with
  | zero =>
    have e := Nat.le_antisymm hi (Nat.zero_le _)
    subst i
    rfl
  | succ n ih =>
    cases i with
    | zero => rw [Nat.sub_zero,chooseSelf,chooseZero]
    | succ i =>
      have h : i≤n := Nat.le_of_succ_le_succ hi
      by_cases e : i=n
      · subst i; rw [Nat.sub_self,chooseSelf,chooseZero]
      · have lt := Nat.lt_of_le_of_ne h e
        have hsub : n-i = (n-i.succ)+1 := subStep n i lt
        rw [Nat.succ_sub_succ,hsub]
        rw [Peanlib.Checked.nat_choose_succ_succ.original n i,Peanlib.Checked.nat_choose_succ_succ.original n (n-i.succ)]
        have h1 := ih i h
        rw [hsub] at h1
        have h2 := ih i.succ (Nat.succ_le_of_lt lt)
        exact (congrArg₂ Nat.add h1 h2).trans (Nat.add_comm _ _)

section Sum
variable {R : Type u} [NonAssocSemiring R]
def sumW (f : Nat→R) (n : Nat) : R := ((List.range n).map f).foldr (·+·) 0
theorem foldAppendW (l r : List R) :
    (l++r).foldr (·+·) 0 = l.foldr (·+·) 0 + r.foldr (·+·) 0 := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons a l ih =>
    change a + (l++r).foldr (·+·) 0 = (a+l.foldr (·+·) 0)+r.foldr (·+·) 0
    rw [ih,add_assoc]
theorem sumSnocW (f : Nat→R) (n : Nat) : sumW f (n+1)=sumW f n+f n := by
  unfold sumW
  rw [rangeSnoc,mapAppend,foldAppendW]
  change _ + (f n+0) = _ + f n
  rw [add_zero]
theorem sumHeadW (f : Nat→R) (n : Nat) :
    sumW f (n+1)=f 0+sumW (fun i=>f (i+1)) n := by
  unfold sumW
  rw [rangeHead]
  change f 0+(((List.range n).map Nat.succ).map f).foldr (·+·) 0 = _
  rw [mapComp]
theorem sumCongrW (f g : Nat→R) (n : Nat) (h : ∀ i, i<n→f i=g i) : sumW f n=sumW g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSnocW,sumSnocW,ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _))),h n (Nat.lt_succ_self _)]
theorem sumAddW (f g : Nat→R) (n : Nat) :
    sumW (fun i=>f i+g i) n=sumW f n+sumW g n := by
  induction n with
  | zero => exact (zero_add _).symm
  | succ n ih =>
    rw [sumSnocW,sumSnocW,sumSnocW,ih]
    calc
      _ = sumW f n + (sumW g n + (f n + g n)) := add_assoc _ _ _
      _ = sumW f n + ((sumW g n + f n) + g n) := congrArg (_+·) (add_assoc _ _ _).symm
      _ = sumW f n + ((f n + sumW g n) + g n) := congrArg (fun z=>_+(z+g n)) (add_comm _ _)
      _ = sumW f n + (f n + (sumW g n + g n)) := congrArg (_+·) (add_assoc _ _ _)
      _ = _ := (add_assoc _ _ _).symm
theorem castAddW (a b : Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero => rw [Nat.add_zero,Nat.cast_zero,add_zero]
  | succ b ih => rw [Nat.add_succ,Nat.cast_succ,Nat.cast_succ,ih,add_assoc]

theorem weightedSum (f : Nat→Nat→R) (n : Nat) :
    sumW (fun i => (chooseNat (n+1) i:R)*f i (n+1-i)) (n+2) =
    sumW (fun i => (chooseNat n i:R)*f i (n+1-i)) (n+1) +
    sumW (fun i => (chooseNat n i:R)*f (i+1) (n-i)) (n+1) := by
  let a := fun i => (chooseNat n i:R)*f i (n+1-i)
  let c := fun i => (chooseNat n i:R)*f (i+1) (n-i)
  have e : sumW (fun i=>a (i+1)) (n+1) + a 0 = sumW a (n+1) := by
    have h := sumHeadW a (n+1)
    rw [sumSnocW a (n+1)] at h
    have hz : a (n+1)=0 := by unfold a; rw [chooseEmpty (Nat.lt_succ_self _),Nat.cast_zero,zero_mul]
    rw [hz,add_zero] at h
    exact (add_comm _ _).trans h.symm
  rw [sumHeadW]
  have h0 : (chooseNat (n+1) 0:R)*f 0 (n+1-0)=a 0 := by unfold a; rw [chooseZero,chooseZero]
  rw [h0]
  have mid := sumCongrW (fun i => (chooseNat (n+1) (i+1):R)*f (i+1) (n+1-(i+1)))
    (fun i => c i + a (i+1)) (n+1) (fun i _ => by
      unfold c a
      rw [Peanlib.Checked.nat_choose_succ_succ.original n i,castAddW,add_mul,Nat.succ_sub_succ])
  rw [mid,sumAddW]
  change a 0+(sumW c (n+1)+sumW (fun i=>a (i+1)) (n+1)) = sumW a (n+1)+sumW c (n+1)
  rw [←e]
  calc
    _ = a 0+(sumW (fun i=>a (i+1)) (n+1)+sumW c (n+1)) := congrArg (_+·) (add_comm _ _)
    _ = (a 0+sumW (fun i=>a (i+1)) (n+1))+sumW c (n+1) := (add_assoc _ _ _).symm
    _ = _ := congrArg (·+sumW c (n+1)) (add_comm _ _)
def sumAntiW (f : Nat→Nat→R) (n : Nat) : R :=
  ((List.Nat.antidiagonal n).map (fun p => f p.1 p.2)).foldr (·+·) 0
theorem sumAntiRange (f : Nat→Nat→R) (n : Nat) :
    sumAntiW f n = sumW (fun i => f i (n-i)) (n+1) := by
  unfold sumAntiW List.Nat.antidiagonal sumW
  rw [mapComp]
theorem weightedAnti (f : Nat→Nat→R) (n : Nat) :
    sumAntiW (fun i j => (chooseNat (n+1) i:R)*f i j) (n+1) =
    sumAntiW (fun i j => (chooseNat n i:R)*f i (j+1)) n +
    sumAntiW (fun i j => (chooseNat n j:R)*f (i+1) j) n := by
  rw [sumAntiRange,sumAntiRange,sumAntiRange]
  have e := weightedSum f n
  apply e.trans
  apply congrArg₂ (·+·)
  · apply sumCongrW
    intro i hi
    have hs := subStep (n+1) i hi
    rw [Nat.succ_sub_succ] at hs
    exact congrArg (fun j => (chooseNat n i:R)*f i j) hs
  · apply sumCongrW
    intro i hi
    exact congrArg (fun c : Nat => (c:R)*f (i+1) (n-i)) (chooseSymmClean n i (Nat.le_of_lt_succ hi))
end Sum
end Peanlib.BinomialWeighted
#print axioms Peanlib.BinomialWeighted.weightedSum
#print axioms Peanlib.BinomialWeighted.weightedAnti
#print axioms Peanlib.BinomialWeighted.chooseSymmClean
