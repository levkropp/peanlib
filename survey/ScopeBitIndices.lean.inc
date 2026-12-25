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

def cleanBitIndexStep (n : Nat) (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) bitMeasure y n → List Nat) : List Nat :=
  if h : n=0 then [] else
    let l := rec (n>>>1) (bitMeasureDecrease n h)
    Bool.casesOn (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1))

def cleanBitIndices : Nat→List Nat := WellFounded.Nat.fix bitMeasure cleanBitIndexStep

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem cleanLandOne (n : Nat) : cleanLand 1 n =
    if _h : n=0 then 0 else if _h' : (decide (n%2=1) : Bool)=true then 1 else 0 := rfl

theorem cleanLandEven (n : Nat) (e : n%2=0) : cleanLand 1 n=0 := by
  rw [cleanLandOne]
  by_cases z : n=0
  · rw [dif_pos z]
  · rw [dif_neg z,e]
    rfl

theorem cleanLandOdd (n : Nat) (e : n%2=1) : cleanLand 1 n=1 := by
  have nz : n≠0 := by
    intro h
    cases h
    exact Nat.noConfusion e
  rw [cleanLandOne,dif_neg nz,e]
  rfl

theorem bitGoSucc (fuel n : Nat) (h : bitMeasure n<fuel+1) :
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep (fuel+1) n h =
    if nz : n=0 then [] else
      let l := WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep fuel (n>>>1)
        (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ h))
      Bool.casesOn (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)) := rfl

theorem bitGoCongr (f g n : Nat) (hf : bitMeasure n<f) (hg : bitMeasure n<g) :
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep f n hf =
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      rw [bitGoSucc,bitGoSucc]
      by_cases nz : n=0
      · rw [dif_pos nz,dif_pos nz]
      · rw [dif_neg nz,dif_neg nz]
        exact congrArg (fun l : List Nat => Bool.casesOn (motive:=fun _=>List Nat) (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)))
          (ih g (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ hf))
            (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ hg)))

theorem bitIndicesFuel (fuel n : Nat) (h : bitMeasure n<fuel) :
    cleanBitIndices n = WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep fuel n h := by
  unfold cleanBitIndices WellFounded.Nat.fix
  exact bitGoCongr _ _ _ _ _

theorem bitIndicesZeroClean : cleanBitIndices 0=[] :=
  (bitIndicesFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem bitIndicesStepClean (n : Nat) (h : n≠0) :
    cleanBitIndices n = Bool.casesOn (cleanLand 1 n != 0) ((cleanBitIndices (n>>>1)).map (·+1))
      (0::(cleanBitIndices (n>>>1)).map (·+1)) := by
  have e := bitIndicesFuel (bitMeasure n+1) n (Nat.lt_succ_self _)
  rw [bitGoSucc,dif_neg h] at e
  exact e.trans (congrArg (fun l : List Nat=>Bool.casesOn (motive:=fun _=>List Nat) (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)))
    (bitIndicesFuel (bitMeasure n) (n>>>1) (bitMeasureDecrease n h)).symm)

end Peanlib.ScopeListSum
