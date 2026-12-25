namespace Peanlib.ScopeListSum

abbrev CountGraph := Peanlib.Compare.nCount
abbrev CleanPhi := Peanlib.Compare.phiNat
abbrev CountTotal := ∀ n k : Nat,NEx (CountGraph n k)
abbrev PhiTotal := ∀ n : Nat,NEx (CountGraph n n)
abbrev CountPeriodLaw := ∀ a t : Nat,CountGraph a a t→∀ k y : Nat,CountGraph a k y→CountGraph a (a+k) (t+y)
abbrev CountShiftMultipleLaw := ∀ a k t x : Nat,CountGraph a a t→CountGraph a k x→
  ∀ m : Nat,CountGraph a (k+a*m) (x+t*m)
abbrev CountShiftBoundLaw := ∀ a k n q t x z : Nat,NLt 0 a→QGraphPA n a q→CountGraph a a t→
  CountGraph a k x→CountGraph a (k+n) z→NLe z (x+t*(q+1))

def intervalCoprime (a k w : Nat) : Nat := ((List.range' k w).filter (Peanlib.Compare.coprimeTest a)).length

theorem countGraphValue (total : CountTotal) (n k : Nat) :
    CountGraph n k (Peanlib.Compare.tally (Peanlib.Compare.coprimeTest n) k) := by
  intro no
  apply total n k
  intro z hz
  have e := Peanlib.Compare.readCount hz
  exact (e ▸ hz : CountGraph n k (Peanlib.Compare.tally (Peanlib.Compare.coprimeTest n) k)) no

theorem filterSnocLength (p : Nat→Bool) (l : List Nat) (x : Nat) :
    ((l++[x]).filter p).length=(l.filter p).length+(if p x then 1 else 0) := by
  induction l with
  | nil =>
    change ([x].filter p).length=0+(if p x then 1 else 0)
    rw [Peanlib.Compare.filteredHead]
    by_cases h:p x=true
    · rw [if_pos h,if_pos h]; rfl
    · rw [if_neg h,if_neg h]; rfl
  | cons a l ih =>
    change ((a::(l++[x])).filter p).length=((a::l).filter p).length+(if p x then 1 else 0)
    rw [Peanlib.Compare.filteredHead,Peanlib.Compare.filteredHead]
    by_cases h:p a=true
    · rw [if_pos h,if_pos h]
      exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
    · rw [if_neg h,if_neg h]
      exact ih

theorem tallySegment (p : Nat→Bool) (k w : Nat) :
    Peanlib.Compare.tally p (k+w)=Peanlib.Compare.tally p k+((List.range' k w).filter p).length := by
  induction w with
  | zero => exact (Nat.add_zero _).symm
  | succ w ih =>
    rw [Nat.add_succ,Peanlib.Compare.tally,divisorRangeSnoc,filterSnocLength,ih]
    by_cases h:p (k+w)=true
    · rw [if_pos h,if_pos h]
      exact (Nat.add_succ _ _).symm
    · rw [if_neg h,if_neg h,Nat.add_zero]

theorem intervalPeriodValue (total : CountTotal) (phiTotal : PhiTotal) (period : CountPeriodLaw) (a k : Nat) :
    intervalCoprime a k a=CleanPhi a := by
  let f := Peanlib.Compare.tally (Peanlib.Compare.coprimeTest a)
  have g := period a (CleanPhi a) ((Peanlib.Compare.nTotientIff phiTotal _ _).mpr rfl) k (f k) (countGraphValue total a k)
  have eq := Peanlib.Compare.readCount g
  have seg := tallySegment (Peanlib.Compare.coprimeTest a) k a
  have both : f k+intervalCoprime a k a=f k+CleanPhi a :=
    seg.symm.trans ((congrArg f (Nat.add_comm k a)).trans (eq.symm.trans (Nat.add_comm _ _)))
  exact (undo _ _).symm.trans ((congrArg (fun t=>t-f k) both).trans (undo _ _))

theorem intervalRawPeriod (total : CountTotal) (phiTotal : PhiTotal) (period : CountPeriodLaw) (a k : Nat) :
    intervalCoprime a k (k+a-k)=CleanPhi a :=
  (congrArg (intervalCoprime a k) (undo k a)).trans (intervalPeriodValue total phiTotal period a k)

theorem intervalBoundValue (total : CountTotal) (phiTotal : PhiTotal) (law : CountShiftBoundLaw)
    (a k n : Nat) (ha:a≠0) : intervalCoprime a k n≤CleanPhi a*(n/a+1) := by
  let f := Peanlib.Compare.tally (Peanlib.Compare.coprimeTest a)
  have h := law a k n (n/a) (CleanPhi a) (f k) (f (k+n))
    ((nLtIff _ _).mpr (Nat.zero_lt_of_ne_zero ha)) (divisorQuotGraph n a)
    ((Peanlib.Compare.nTotientIff phiTotal _ _).mpr rfl) (countGraphValue total a k) (countGraphValue total a (k+n))
  have bound := (nLeIff _ _).mp h
  have seg := tallySegment (Peanlib.Compare.coprimeTest a) k n
  have le := Eq.mp (congrArg (fun t=>t≤f k+CleanPhi a*(n/a+1)) seg) bound
  obtain ⟨w,e⟩ := Nat.le.dest le
  have e' : f k+(intervalCoprime a k n+w)=f k+CleanPhi a*(n/a+1) := (Nat.add_assoc _ _ _).symm.trans e
  exact Nat.le.intro ((undo _ _).symm.trans ((congrArg (fun t=>t-f k) e').trans (undo _ _)))

theorem intervalRawBound (total : CountTotal) (phiTotal : PhiTotal) (law : CountShiftBoundLaw)
    (a k n : Nat) (ha:a≠0) : intervalCoprime a k (k+n-k)≤CleanPhi a*(n/a+1) :=
  Eq.mpr (congrArg (fun w=>intervalCoprime a k w≤CleanPhi a*(n/a+1)) (undo k n)) (intervalBoundValue total phiTotal law a k n ha)

end Peanlib.ScopeListSum
