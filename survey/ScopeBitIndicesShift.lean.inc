namespace Peanlib.ScopeListSum

abbrev BitEvenLaw := ∀ n q r : Nat, QGraphPA (2*n) 2 q → RGraphPA (2*n) 2 r → NPair (q=n) (r=0)
abbrev BitOddLaw := ∀ n q r : Nat, QGraphPA (2*n+1) 2 q → RGraphPA (2*n+1) 2 r → NPair (q=n) (r=1)

theorem bitEvenValue (claim : BitEvenLaw) (n : Nat) : cleanBitIndices (2*n)=(cleanBitIndices n).map (·+1) := by
  have p : (2*n)/2=n ∧ (2*n)%2=0 := by
    apply Decidable.byContradiction
    intro bad
    apply claim n _ _ (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  by_cases hn : n=0
  · cases hn
    have e : cleanBitIndices 0=[] := bitIndicesZeroClean
    exact e.trans (congrArg (List.map (·+1)) e).symm
  · have hn' : 2*n≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pos_of_ne_zero hn))
    have e := bitIndicesStepClean (2*n) hn'
    change cleanBitIndices (2*n)=Bool.casesOn (cleanLand 1 (2*n) != 0)
      ((cleanBitIndices ((2*n)/2)).map (·+1)) (0::(cleanBitIndices ((2*n)/2)).map (·+1)) at e
    rw [cleanLandEven _ p.2,p.1] at e
    exact e

theorem bitOddValue (claim : BitOddLaw) (n : Nat) : cleanBitIndices (2*n+1)=0::(cleanBitIndices n).map (·+1) := by
  have p : (2*n+1)/2=n ∧ (2*n+1)%2=1 := by
    apply Decidable.byContradiction
    intro bad
    apply claim n _ _ (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  have hn' : 2*n+1≠0 := fun h=>by cases h
  have e := bitIndicesStepClean (2*n+1) hn'
  change cleanBitIndices (2*n+1)=Bool.casesOn (cleanLand 1 (2*n+1) != 0)
    ((cleanBitIndices ((2*n+1)/2)).map (·+1)) (0::(cleanBitIndices ((2*n+1)/2)).map (·+1)) at e
  rw [cleanLandOdd _ p.2,p.1] at e
  exact e

theorem bitMapZero (l : List Nat) : l.map (·+0)=l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

theorem bitMapSucc (l : List Nat) (k : Nat) : (l.map (·+k)).map (·+1)=l.map (·+(k+1)) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (x+k+1)) ih

theorem bitMulScan (evenLaw : BitEvenLaw) (n k : Nat) :
    cleanBitIndices (mulScan 2 n k)=(cleanBitIndices n).map (·+k) := by
  induction k with
  | zero => exact (bitMapZero _).symm
  | succ k ih =>
    exact (bitEvenValue evenLaw (mulScan 2 n k)).trans ((congrArg (List.map (·+1)) ih).trans (bitMapSucc _ k))

theorem bitPowerShiftValue (app : AppendLaw) (trace : MulPowerTraceLaw) (evenLaw : BitEvenLaw) (k n : Nat) :
    cleanBitIndices (Nat.pow 2 k*n)=(cleanBitIndices n).map (·+k) :=
  (congrArg cleanBitIndices (mulScanPower app trace 2 n k)).symm.trans (bitMulScan evenLaw n k)

theorem bitOneValue (oddLaw : BitOddLaw) : cleanBitIndices 1=[0] :=
  (bitOddValue oddLaw 0).trans (congrArg (fun l=>0::l.map (·+1)) bitIndicesZeroClean)

end Peanlib.ScopeListSum
