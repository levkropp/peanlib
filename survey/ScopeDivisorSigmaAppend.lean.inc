namespace Peanlib.ScopeListSum

theorem divisorRangeSnoc (a k : Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (divisorRangeUpperEq a k)))

theorem divNatFilterAppend (n : Nat) (l r : List Nat) : divNatFilter n (l++r)=divNatFilter n l++divNatFilter n r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change divNatFilter n (a::(l++r))=divNatFilter n (a::l)++divNatFilter n r
    rw [divNatFilterStep,divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
      rw [e]
      exact congrArg (List.cons a) ih
    · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
      rw [e]
      exact ih

theorem divisorListProperAppend (self : SelfDvdLaw) (n : Nat) (hn:n≠0) :
    divisorNatList n=properDivisorNatList n++[n] := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    change divNatFilter n.succ (List.range' 1 (n+1))=divNatFilter n.succ (List.range' 1 n)++[n.succ]
    rw [divisorRangeSnoc,divNatFilterAppend]
    have e : 1+n=n.succ := Nat.add_comm 1 n
    have one : divNatFilter n.succ [n.succ]=[n.succ] := by
      rw [divNatFilterStep]
      have h : @decide (n.succ∣n.succ) (cleanDvdDec _ _)=true := @decide_eq_true _ (cleanDvdDec _ _) (divisorDvdValue (self n.succ))
      rw [h]
      rfl
    exact congrArg (divNatFilter n.succ (List.range' 1 n)++·) ((congrArg (fun x=>divNatFilter n.succ [x]) e).trans one)

theorem sigmaSumAppend (l r : List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

theorem divisorPlainSumProperAdd (self : SelfDvdLaw) (n : Nat) : divisorPlainSum n=properPlainSum n+n := by
  by_cases hn:n=0
  · subst n; rfl
  · exact (sigmaMapIdSum (divisorNatList n)).trans ((congrArg sumNat (divisorListProperAppend self n hn)).trans
      ((sigmaSumAppend (properDivisorNatList n) [n]).trans (congrArg₂ Nat.add (sigmaMapIdSum (properDivisorNatList n)).symm (Nat.add_zero n))))

abbrev cleanPerfect (n : Nat) := properPlainSum n=n ∧ 0<n

theorem twoMulValue (n : Nat) : 2*n=n+n :=
  (Nat.succ_mul 1 n).trans (congrArg (·+n) (Nat.one_mul n))

end Peanlib.ScopeListSum

