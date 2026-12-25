namespace Peanlib.ScopeListSum

theorem dvdModClean (m n : Nat) : m∣n ↔ n%m=0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (remZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(remZero n).symm.trans e⟩
    | succ m => exact ⟨n/m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_+·) e)⟩

def cleanDvdDec (m n : Nat) : Decidable (m∣n) :=
  decidable_of_decidable_of_iff (dvdModClean m n).symm

def minFacMeasure (n k : Nat) : Nat := n.sqrt+2-k

theorem minFacMeasureDecrease (n k : Nat) (h : ¬ n<k*k) :
    minFacMeasure n (k+2)<minFacMeasure n k := by
  have hsq := Nat.le_of_not_gt h
  have root := MinFacRoot.rootCorrect n
  have hk : k≤n.sqrt := Nat.le_of_not_gt (fun q=>Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul q q) hsq) root.2)
  let limit := n.sqrt+2
  let d := limit-(k+2)
  have hk2 : k+2≤limit := Nat.add_le_add_right hk 2
  have sum := addSub hk2
  have e : k+(d+2)=limit :=
    ((Nat.add_assoc k 2 d).trans (congrArg (k+·) (Nat.add_comm 2 d))).symm.trans sum
  exact Eq.mp (congrArg (Nat.lt d) (readSub e)) (Nat.lt_trans (Nat.lt_succ_self d) (Nat.lt_succ_self (d+1)))

def cleanMinFacStep (n k : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (minFacMeasure n) y k → Nat) : Nat :=
  if h : n<k*k then n else
    @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>rec (k+2) (minFacMeasureDecrease n k h))

def cleanMinFacAux (n : Nat) : Nat → Nat := WellFounded.Nat.fix (minFacMeasure n) (cleanMinFacStep n)

def cleanMinFac (n : Nat) : Nat := @ite Nat (2∣n) (cleanDvdDec 2 n) 2 (cleanMinFacAux n 3)

theorem minFacGoLower (n k f : Nat) (h : minFacMeasure n k<f) (hn : 2≤n) (hk : 2≤k) :
    2≤WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h := by
  induction f generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change 2≤(if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
      (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2) (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]; exact hn
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]; exact hk
      · rw [dif_neg h2]
        exact ih _ _ (Nat.le_trans hk (Nat.le_add_right k 2))

theorem cleanMinFacLower (n : Nat) (hn : 2≤n) : 2≤cleanMinFac n := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minFacGoLower n 3 _ _ hn (Nat.le_succ _)

def cleanFactorsStep (n : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n → List Nat) : List Nat :=
  Nat.casesOn (motive:=fun n : Nat=>((y : Nat)→y<n→List Nat)→List Nat) n
    (fun _=>[])
    (fun k=>Nat.casesOn (motive:=fun k : Nat=>((y : Nat)→y<k+1→List Nat)→List Nat) k
      (fun _=>[]) (fun t r=>let m:=cleanMinFac (t+2); m::r ((t+2)/m) (digitDecrease (cleanMinFacLower (t+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t)))) (Nat.succ_pos t.succ))))
    rec

def cleanPrimeFactorsList : Nat→List Nat := WellFounded.Nat.fix (fun x : Nat=>x) cleanFactorsStep

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem minFacGoDvd (n k f : Nat) (h : minFacMeasure n k<f) :
    WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h ∣ n := by
  induction f generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change (if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
      (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2) (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h)))) ∣ n
    by_cases h1 : n<k*k
    · exact Eq.mpr (congrArg (fun t=>t∣n) (dif_pos h1)) ⟨1,(Nat.mul_one n).symm⟩
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]; exact h2
      · rw [dif_neg h2]
        exact ih _ _

theorem cleanMinFacDvd (n : Nat) : cleanMinFac n ∣ n := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minFacGoDvd n 3 _ _

theorem factorsGoTwo (fuel n : Nat) (h : n+2<fuel+1) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep (fuel+1) (n+2) h =
      cleanMinFac (n+2)::WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep fuel ((n+2)/cleanMinFac (n+2))
        (Nat.lt_of_lt_of_le (digitDecrease (cleanMinFacLower (n+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) (Nat.succ_pos n.succ)) (Nat.le_of_lt_succ h)) := rfl

theorem factorsGoCongr (f g n : Nat) (hf : n<f) (hg : n<g) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep f n hf =
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          rw [factorsGoTwo,factorsGoTwo]
          exact congrArg (List.cons (cleanMinFac (n+2))) (ih _ _ _ _)

theorem factorsFuel (fuel n : Nat) (h : n<fuel) :
    cleanPrimeFactorsList n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep fuel n h := by
  unfold cleanPrimeFactorsList WellFounded.Nat.fix
  exact factorsGoCongr _ _ _ _ _

theorem cleanFactorsZero : cleanPrimeFactorsList 0=[] :=
  (factorsFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanFactorsOne : cleanPrimeFactorsList 1=[] :=
  (factorsFuel 2 1 (Nat.lt_succ_self _)).trans rfl

theorem cleanFactorsTwoStep (n : Nat) :
    cleanPrimeFactorsList (n+2)=cleanMinFac (n+2)::cleanPrimeFactorsList ((n+2)/cleanMinFac (n+2)) := by
  have e := factorsFuel (n+3) (n+2) (Nat.lt_succ_self _)
  rw [factorsGoTwo] at e
  have tail := factorsFuel (n+2) ((n+2)/cleanMinFac (n+2))
    (digitDecrease (cleanMinFacLower (n+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) (Nat.succ_pos n.succ))
  exact e.trans (congrArg (List.cons (cleanMinFac (n+2))) tail.symm)
end Peanlib.ScopeListSum
