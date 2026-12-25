import GraphBridge
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.ScopeListSum
theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)

end Peanlib.ScopeListSum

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

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open Peanlib.Compare
def quotientScan (b n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => quotientScan b n i / b

theorem quotientShift (b n i : Nat) : quotientScan b n (i+1)=quotientScan b (n/b) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t/b) ih


theorem quotientScanZero (b i : Nat) : quotientScan b 0 i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change quotientScan b 0 i / b = 0
    rw [ih]
    cases b with
    | zero => rfl
    | succ b =>
      have h := divLower 0 (b+1)
      cases e : 0/(b+1) with
      | zero => rfl
      | succ q =>
        rw [e] at h
        exact False.elim (Nat.not_lt_of_ge h (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos q)))

abbrev AccessBelow (xs : List Nat) := List.below (motive := fun _ => Nat → Option Nat) xs

def cleanGetOpt (xs : List Nat) (i : Nat) : Option Nat :=
  List.brecOn (motive := fun _ => Nat → Option Nat) xs (fun l f j =>
    let g := List.rec (motive := fun t => ((cleanLand 1 (Nat.shiftRight 2 t.ctorIdx) ≠ 1) → AccessBelow t → Option Nat) → AccessBelow t → Option Nat)
      (fun el => el (fun h => Nat.noConfusion h))
      (fun a _t _ _ => Nat.casesOn j (fun _=>some a) (fun k v=>v.1 k)) l
    g (fun _ _=>none) f) i

def cleanGetD (xs : List Nat) (i : Nat) : Nat := (cleanGetOpt xs i).getD 0

theorem getDScan (b n i : Nat) (hb : 2≤b) :
    cleanGetD (cleanDigits b n) i=quotientScan b n i % b := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanDigitsZero,quotientScanZero]
      exact (Nat.zero_mod b).symm
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)]
      cases i with
      | zero => rfl
      | succ i =>
        change cleanGetD (cleanDigits b ((n+1)/b)) i=quotientScan b (n+1) (i+1)%b
        rw [quotientShift]
        exact ih _ (digitDecrease hb (Nat.succ_pos n)) i

theorem accessTrace (b n k a c : Nat)
    (table : Table a c (k+1) (quotientScan b n)) :
    ∀ j u v, NLt j k → Cell a c j u → Cell a c (j+1) v → nQuot u b v := by
  intro j u v hj hu hv
  have h := (nLtIff _ _).mp hj
  have e := cellUnique hu (table j ((nLtIff _ _).mpr (Nat.lt_trans h (Nat.lt_succ_self k))))
  have f := cellUnique hv (table (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))
  cases e
  cases f
  exact (ndivIff _ _ _).mpr rfl

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum
open Peanlib.Compare

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

theorem headGetD (xs : List Nat) : xs.head! = cleanGetD xs 0 := by
  cases xs <;> rfl

end Peanlib.ScopeListSum





namespace Peanlib.DigitAccessExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactAccess : ∀ n i : Nat, ∀ {b : Nat}, 2≤b → cleanGetD (cleanDigits b n) i = n / Nat.pow b i % b := by
  intro n i b hb
  let f := quotientScan b n
  let p := Nat.pow b i
  let q := n/p
  let d := cleanGetD (cleanDigits b n) i
  have hD : d=f i%b := getDScan b n i hb
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro append law
  apply tableExists append f (i+1)
  intro a exD
  apply exD
  intro c table
  have h0 := table 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ i))
  have hi := table i ((nLtIff _ _).mpr (Nat.lt_succ_self i))
  have hr := (nmodIff (f i) b d).mpr hD
  have hq := (ndivIff n p q).mpr rfl
  have hp := (nPowerIff Peanlib.Checked.power_total.exportedNegative b i p).mpr rfl
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) (Nat.lt_of_succ_le hb)
  exact deny (law b n i a c (f i) d p q (q%b) ((nltIff _ _).mpr bp) h0 (accessTrace b n i a c table) hi hr hp hq ((nmodIff _ _ _).mpr rfl))

theorem exactHead : ∀ {b n : Nat}, b≠1 → (cleanDigits b n).head! = n%b := by
  intro b n H
  cases b with
  | zero => cases n with
    | zero => rfl
    | succ n => exact (modZero (n+1)).symm
  | succ b =>
    cases b with
    | zero => exact False.elim (H rfl)
    | succ b =>
      exact (headGetD _).trans ((exactAccess n 0 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b)))).trans (congrArg (fun q=>q%(b+2)) (divOneClean n)))
end Peanlib.DigitAccessExact
#print axioms Peanlib.DigitAccessExact.exactAccess
#print axioms Peanlib.DigitAccessExact.exactHead
