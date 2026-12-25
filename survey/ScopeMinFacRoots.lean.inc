namespace Peanlib.ScopeListSum.MinFacRoot

open Peanlib.ScopeListSum

theorem doubleClean (n : Nat) : 2*n=n+n :=
  (Nat.succ_mul 1 n).trans (congrArg (fun x=>x+n) (Nat.one_mul n))

-- Bounds on floor division, the binary logarithm and Newton's method.
-- We use the defining recursions and elementary arithmetic throughout.
theorem cancelAdd {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a)

theorem divLower (n k : Nat) : k * (n / k) ≤ n := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    exact Nat.le.intro (splitNat (Nat.succ_pos k) n)

theorem divUpper (n : Nat) {k : Nat} (hk : 0 < k) : n < k * (n / k + 1) := by
  have e := Nat.add_lt_add_left (Nat.mod_lt n hk) (k * (n / k))
  rw [splitNat hk n] at e
  rw [Nat.mul_succ]
  exact e

theorem halfBounds {n : Nat} (h : 2 ≤ n) : 0 < n / 2 ∧ n / 2 < n := by
  have p : 0 < n / 2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have t := divUpper n (Nat.succ_pos 1)
    rw [e] at t
    exact Nat.not_lt_of_ge h t
  have t := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ Nat.zero_lt_one) p
  rw [Nat.one_mul] at t
  exact ⟨p,Nat.lt_of_lt_of_le t (divLower n 2)⟩

noncomputable abbrev logFuel (fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ f t => (Nat.ble 2 t).rec 0 (f (t / 2)).succ) fuel n

def logSpec (n l : Nat) :=
  n < Nat.pow 2 l.succ ∧ (0 < n → Nat.pow 2 l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : Nat.pow 2 u.succ = 2 * Nat.pow 2 u := Nat.mul_comm _ _
  refine ⟨?_,fun _ => ?_,fun eq => ?_⟩
  · rw [e]
    exact Nat.lt_of_lt_of_le (divUpper n (Nat.succ_pos 1)) (Nat.mul_le_mul_left 2 h.1)
  · rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.2.1 (halfBounds p).1)) (divLower n 2)
  · subst n
    exact False.elim (Nat.not_lt_zero _ p)

theorem logZero : logSpec 0 0 :=
  ⟨Nat.succ_pos 1, fun p => p,fun _ => rfl⟩

theorem logBounds (fuel n : Nat) (p : n ≤ fuel) : logSpec n (logFuel fuel n) := by
  induction fuel generalizing n with
  | zero => cases p; exact logZero
  | succ k ih =>
    cases n with
    | zero => exact logZero
    | succ n =>
      cases n with
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => nomatch e⟩
      | succ n =>
        have h : 2 ≤ n.succ.succ := Nat.succ_le_succ (Nat.succ_pos _)
        exact logNext h (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (halfBounds h).2 p)))

theorem binaryLogSpec (n : Nat) : logSpec n n.log2 :=
  logBounds n n (Nat.le_refl n)

theorem twoMono {m n : Nat} (e : m ≤ n) : Nat.pow 2 m ≤ Nat.pow 2 n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + Nat.pow 2 n) (Nat.mul_one (Nat.pow 2 n)).symm))

theorem twoAdd (a b : Nat) : Nat.pow 2 (a+b) = Nat.pow 2 a * Nat.pow 2 b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * Nat.pow 2 n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (Nat.pow 2 i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [doubleClean,twoAdd] at v
  rw [shiftNat,Nat.one_mul]
  exact v

theorem halfAM {a b t : Nat} (ha : a ≤ t) (h : a + b ≤ t + t) : a*b ≤ t*t := by
  obtain ⟨u,e⟩ := Nat.le.dest ha
  have hb : b ≤ t + u := by
    apply cancelAdd (a := a)
    rw [Nat.add_comm t u, ← Nat.add_assoc, e]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_left a hb)
  rw [Nat.mul_add, Nat.mul_comm a t]
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) (t*a)
  rw [← Nat.mul_add, e] at v
  exact v

theorem productBound {a b t : Nat} (h : a + b ≤ t + t) : a*b ≤ t*t := by
  by_cases ha : a ≤ t
  · exact halfAM ha h
  have hb : b ≤ t := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left e t) (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge ha)) b))
  rw [Nat.mul_comm,Nat.add_comm a b] at *
  exact halfAM hb h

abbrev newGuess (n k : Nat) := (k + n/k)/2
def safe (n k : Nat) := n < k.succ * k.succ
theorem guessSafe {n k : Nat} (p : 0 < k) : safe n (newGuess n k) := by
  have e := divUpper (k + n/k) (Nat.succ_pos 1)
  rw [doubleClean] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [doubleClean] at v
  exact Nat.le_trans (Nat.mul_le_mul_left k (cancelAdd v)) (divLower n k)

abbrev rootStep (n k : Nat) (cont : (j : Nat) → j < k → Nat) :=
  if e : newGuess n k < k then cont (newGuess n k) e else k

abbrev rootRun (n fuel k : Nat) (h : k < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x => x) (rootStep n) fuel k h

theorem rootFuel (n k : Nat) : Nat.sqrt.iter n k =
    rootRun n (WellFounded.Nat.eager (k+1)) k (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.sqrt.iter
  rfl

abbrev rootSpec (n k : Nat) := k*k ≤ n ∧ n < k.succ*k.succ

theorem runRootSpec (n fuel k : Nat) (h : k < fuel) (upper : safe n k) :
    rootSpec n (rootRun n fuel k h) := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    have dec (e : newGuess n k < k) : newGuess n k < f :=
      Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h)
    change rootSpec n (if e : newGuess n k < k then rootRun n f _ (dec e) else k)
    by_cases e : newGuess n k < k
    · rw [dif_pos e]
      exact ih _ _ (guessSafe (Nat.lt_of_le_of_lt (Nat.zero_le _) e))
    · rw [dif_neg e]
      exact ⟨guessStops e, upper⟩

theorem rootCorrect (n : Nat) : rootSpec n n.sqrt := by
  unfold Nat.sqrt
  by_cases small : n ≤ 1
  · rw [if_pos small]
    cases n with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
    | succ n =>
      cases Nat.le_of_succ_le_succ small
      exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  · rw [if_neg small, rootFuel]
    exact runRootSpec n _ _ _ (Nat.lt_of_lt_of_le (shiftBound n)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))


end Peanlib.ScopeListSum.MinFacRoot
