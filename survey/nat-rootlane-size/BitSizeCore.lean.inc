namespace Peanlib.ScopeListSum

def logFuel : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => bif Nat.ble 2 n then (logFuel k (n/2)).succ else 0

theorem logFuelCongr (f g n : Nat) (hf : n≤f) (hg : n≤g) : logFuel f n=logFuel g n := by
  induction f generalizing g n with
  | zero =>
    cases n with
    | zero => cases g <;> rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    cases g with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Nat.not_succ_le_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
          exact congrArg Nat.succ (ih g ((n+2)/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hf)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hg)))

theorem logFuelCore (f n : Nat) :
    logFuel f n = Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif Nat.ble 2 n then (logFuel f (n/2)).succ else 0) =
      Bool.rec 0 ((Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f (n/2)).succ) (Nat.ble 2 n)
    rw [ih]
    cases Nat.ble 2 n <;> rfl

theorem logFuelEq (n : Nat) : logFuel n n=Nat.log2 n := logFuelCore n n

theorem log2TwoStepClean (n : Nat) : Nat.log2 (n+2)=Nat.log2 ((n+2)/2)+1 := by
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
  have eqf := logFuelCongr (n+1) ((n+2)/2) ((n+2)/2) (Nat.le_of_lt_succ qlt) (Nat.le_refl _)
  exact (logFuelEq (n+2)).symm.trans (congrArg Nat.succ (eqf.trans (logFuelEq ((n+2)/2))))

def bitMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitMeasureDecrease (n : Nat) (h : n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have hs : n+2≠0 := fun h=>by cases h
      have log := log2TwoStepClean n
      change bitMeasure ((n+2)/2)<bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,log]
      by_cases q : (n+2)/2=0
      · rw [if_pos q]; exact Nat.zero_lt_succ _
      · rw [if_neg q]; exact Nat.lt_succ_self _


end Peanlib.ScopeListSum
