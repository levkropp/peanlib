namespace Peanlib.ScopeListSum

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)

def cleanDigitStep (b : Nat) (hb : 2≤b) (n : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat => x<y) (fun x : Nat=>x) y n → List Nat) : List Nat :=
  Nat.casesOn (motive := fun x : Nat => ((y : Nat) → InvImage (fun j k : Nat=>j<k) (fun t : Nat=>t) y x → List Nat) → List Nat) n
    (fun _ => []) (fun k r => (k+1)%b :: r ((k+1)/b) (digitDecrease hb (Nat.succ_pos k))) rec

def cleanDigitsAux (b : Nat) (hb : 2≤b) : Nat → List Nat :=
  WellFounded.Nat.fix (fun x : Nat => x) (cleanDigitStep b hb)

def cleanDigits : Nat → Nat → List Nat
  | 0 => Nat.digitsAux0
  | 1 => Nat.digitsAux1
  | b+2 => cleanDigitsAux (b+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b)))

theorem digitGoCongr (b : Nat) (hb : 2≤b) (fuel1 fuel2 n : Nat)
    (h1 : n<fuel1) (h2 : n<fuel2) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel1 n h1 =
    WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel2 n h2 := by
  induction fuel1 generalizing fuel2 n with
  | zero => exact False.elim (Nat.not_lt_zero n h1)
  | succ f ih =>
    cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero n h2)
    | succ g =>
      cases n with
      | zero => rfl
      | succ k =>
        have hq := digitDecrease hb (Nat.succ_pos k)
        exact congrArg (List.cons ((k+1)%b)) (ih g ((k+1)/b) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ h1)) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ h2)))

theorem digitsAuxFuel (b : Nat) (hb : 2≤b) (fuel n : Nat) (h : n<fuel) :
    cleanDigitsAux b hb n = WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel n h := by
  unfold cleanDigitsAux WellFounded.Nat.fix
  exact digitGoCongr b hb _ _ _ _ _

theorem cleanDigitsAuxZero (b : Nat) (hb : 2≤b) : cleanDigitsAux b hb 0=[] := by
  exact (digitsAuxFuel b hb 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanDigitsAuxSucc (b : Nat) (hb : 2≤b) (k : Nat) :
    cleanDigitsAux b hb (k+1) = (k+1)%b :: cleanDigitsAux b hb ((k+1)/b) := by
  have h := digitsAuxFuel b hb (k+2) (k+1) (Nat.lt_succ_self _)
  exact h.trans (congrArg (List.cons ((k+1)%b))
    (digitsAuxFuel b hb (k+1) ((k+1)/b) (digitDecrease hb (Nat.succ_pos k))).symm)

theorem cleanDigitsZero (b : Nat) : cleanDigits b 0=[] := by
  cases b with
  | zero => rfl
  | succ b =>
    cases b with
    | zero => rfl
    | succ b => exact cleanDigitsAuxZero (b+2) _

theorem cleanDigitsStepEq {b n : Nat} (hb : 2≤b) (hn : 0<n) :
    cleanDigits b n = n%b :: cleanDigits b (n/b) := by
  cases b with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hb)
  | succ b =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hb))
    | succ b =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hn)
      | succ n => exact cleanDigitsAuxSucc (b+2) _ n

end Peanlib.ScopeListSum
