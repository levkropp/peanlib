import GraphBridge
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.ScopeListSum
open Peanlib.Compare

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


namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem divDivPositive (n a b : Nat) (ha : 0<a) (hb : 0<b) :
    (n/a)/b = n/(a*b) := by
  let q := n/a/b
  let r := a*((n/a)%b)+n%a
  have rb : r < a*b := by
    unfold r
    have h := Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h' : a*((n/a)%b)+a ≤ a*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E : (a*b)*q+r=n := calc
    (a*b)*q+r = a*(b*q+(n/a)%b)+n%a := by
      unfold q r
      rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _ = a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _ = n := splitNat ha n
  have hpos : 0<a*b := Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hpos) (E.trans (splitNat hpos n).symm)).1

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

def quotientScan (b n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => quotientScan b n i / b

theorem quotientShift (b n i : Nat) : quotientScan b n (i+1)=quotientScan b (n/b) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t/b) ih

theorem quotientEnd (b n : Nat) (hb : 2≤b) : quotientScan b n (cleanDigits b n).length=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cleanDigitsZero]; rfl
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)]
      change quotientScan b (n+1) ((cleanDigits b ((n+1)/b)).length+1)=0
      exact (quotientShift b (n+1) _).trans (ih _ (digitDecrease hb (Nat.succ_pos n)))


theorem quotientPow (b n i : Nat) (hb : 0<b) :
    quotientScan b n i = n/(Nat.pow b i) := by
  induction i with
  | zero => exact (divOneClean n).symm
  | succ i ih =>
    change quotientScan b n i / b = n/(Nat.pow b i*b)
    rw [ih]
    exact divDivPositive n _ _ (Nat.pow_pos hb) hb

theorem quotientLive (b n i : Nat) (hb : 2≤b) (hi : i<(cleanDigits b n).length) :
    0<quotientScan b n i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [cleanDigitsZero] at hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases i with
      | zero => exact Nat.succ_pos _
      | succ i =>
        rw [cleanDigitsStepEq hb (Nat.succ_pos n)] at hi
        rw [quotientShift]
        exact ih _ (digitDecrease hb (Nat.succ_pos n)) _ (Nat.lt_of_succ_lt_succ hi)

abbrev DigitLengthPA (b n l : Nat) :=
  nPair (b=0 → nPair (n=0 → l=0) (n≠0 → l=1))
  (nPair (b=1 → l=n)
    (nle 2 b → nPair (n=0 → l=0)
    (nPair (∀ p, nTrace (fun _ x=>x*b) l p → nle (n+1) p)
      (n≠0 → nPair (nle 1 l) (∀ k p, k+1=l → nTrace (fun _ x=>x*b) k p → nle p n)))))

theorem unaryDigitsLength (n : Nat) : (cleanDigits 1 n).length=n := by
  change (List.replicate n 1).length=n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem digitLengthGraph (total : ∀ a n, nEx (nTrace (fun _ x=>x*a) n))
    (b n : Nat) : DigitLengthPA b n (cleanDigits b n).length := by
  intro deny
  apply deny
  · intro e
    cases e
    intro deny'
    apply deny'
    · intro h; cases h; rfl
    · intro h
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => rfl
  · intro deny'
    apply deny'
    · intro e; cases e; exact unaryDigitsLength n
    · intro hr deny''
      have hb : 2≤b := (nleIff _ _).mp hr
      have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) (Nat.lt_of_succ_le hb)
      apply deny''
      · intro e; cases e; rw [cleanDigitsZero]; rfl
      · intro deny'''
        apply deny'''
        · intro p hp
          have e := (nPowerIff total b (cleanDigits b n).length p).mp hp
          change p = Nat.pow b (cleanDigits b n).length at e
          have ep : 0<p := e.symm ▸ Nat.pow_pos bp
          have h := quotientEnd b n hb
          rw [quotientPow b n _ bp, ← e] at h
          have u := divUpper n ep
          rw [h,Nat.zero_add,Nat.mul_one] at u
          exact (nltIff _ _).mpr u
        · intro nz deny''''
          have hn := Nat.pos_of_ne_zero nz
          apply deny''''
          · apply (nltIff _ _).mpr
            rw [cleanDigitsStepEq hb hn]
            exact Nat.succ_pos _
          · intro k p ek hp
            have e := (nPowerIff total b k p).mp hp
            change p = Nat.pow b k at e
            have h := quotientLive b n k hb (ek ▸ Nat.lt_succ_self k)
            rw [quotientPow b n k bp, ← e] at h
            apply (nleIff _ _).mpr
            have v := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_one] at v
            exact Nat.le_trans v (divLower n p)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem appendLengthClean (xs ys : List Nat) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem replicateLengthClean (k x : Nat) : (List.replicate k x).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

end Peanlib.ScopeListSum

namespace Peanlib.DigitLengthExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactLe : ∀ {b k : Nat}, 1<b → ∀ n : Nat, (cleanDigits b n).length≤k ↔ n<(Nat.pow b k) := by
  intro b k hb n
  have c := Replay.exportedNegative b n (cleanDigits b n).length k (Nat.pow b k) ((nleIff _ _).mpr hb) (digitLengthGraph Peanlib.Checked.power_total.exportedNegative b n) ((nPowerIff Peanlib.Checked.power_total.exportedNegative b k (Nat.pow b k)).mpr rfl)
  constructor
  · intro H; exact (nltIff _ _).mp (fun no=>c (fun fwd rev=>fwd ((nleIff _ _).mpr H) no))
  · intro H; exact (nleIff _ _).mp (fun no=>c (fun fwd rev=>rev ((nltIff _ _).mpr H) no))

theorem exactAppend : ∀ {n b : Nat}, 1<b → ∀ l : Nat, n<Nat.pow b l → ((cleanDigits b n) ++ List.replicate (l-(cleanDigits b n).length) 0).length=l := by
  intro n b hb l H
  have h := (exactLe hb n).mpr H
  calc
    ((cleanDigits b n) ++ List.replicate (l-(cleanDigits b n).length) 0).length = (cleanDigits b n).length+(l-(cleanDigits b n).length) := (appendLengthClean _ _).trans (congrArg (fun k=>(cleanDigits b n).length+k) (replicateLengthClean _ _))
    _ = l := Peanlib.Compare.addSub h
end Peanlib.DigitLengthExact
#print axioms Peanlib.DigitLengthExact.exactLe
#print axioms Peanlib.DigitLengthExact.exactAppend
