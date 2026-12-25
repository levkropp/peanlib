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


theorem cleanDigitsNonempty (b n : Nat) (hn : n≠0) : cleanDigits b n≠[] := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    cases b with
    | zero => intro h; cases h
    | succ b =>
      cases b with
      | zero => intro h; cases h
      | succ b =>
        rw [cleanDigitsStepEq (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))) (Nat.succ_pos n)]
        intro h; cases h

theorem lastPred (l : List Nat) (H : l≠[]) : l.length-1+1=l.length := by
  cases l with
  | nil => exact False.elim (H rfl)
  | cons a l => rfl

theorem lastGetD (l : List Nat) : ∀ H : l≠[], l.getLast H=cleanGetD l (l.length-1) := by
  induction l with
  | nil => intro H; exact False.elim (H rfl)
  | cons a l ih =>
    intro H
    cases l with
    | nil => rfl
    | cons b l =>
      have ht : b::l≠[] := by intro e; cases e
      have e : (a::b::l).length-1=(b::l).length-1+1 := rfl
      rw [List.getLast_cons ht,e]
      exact ih ht

theorem lastReplicateOne (k : Nat) : ∀ H : List.replicate (k+1) 1≠[], (List.replicate (k+1) 1).getLast H=1 := by
  induction k with
  | zero => intro H; rfl
  | succ k ih =>
    intro H
    have ht : List.replicate (k+1) 1≠[] := by intro e; cases e
    exact (List.getLast_cons ht).trans (ih ht)

theorem lastValue (b n : Nat) (hb : 2≤b) (H : cleanDigits b n≠[]) :
    (cleanDigits b n).getLast H = n/(Nat.pow b ((cleanDigits b n).length-1))%b := by
  have h := lastGetD (cleanDigits b n) H
  exact h.trans ((getDScan b n ((cleanDigits b n).length-1) hb).trans
    (congrArg (fun t=>t%b) (quotientPow b n _ (Nat.lt_trans (Nat.zero_lt_succ _) (Nat.lt_of_succ_le hb)))))

end Peanlib.ScopeListSum


namespace Peanlib.DigitLastExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactNonzero : ∀ b : Nat, ∀ {n : Nat}, ∀ H : n≠0, (cleanDigits b n).getLast (cleanDigitsNonempty b n H)≠0 := by
  intro b n H
  cases b with
  | zero =>
    cases n with
    | zero => exact False.elim (H rfl)
    | succ n => intro e; cases e
  | succ b =>
    cases b with
    | zero =>
      cases n with
      | zero => exact False.elim (H rfl)
      | succ n => exact fun e=>Nat.noConfusion ((lastReplicateOne n (cleanDigitsNonempty 1 (n+1) H)).symm.trans e)
    | succ b =>
      let a := b+2
      have hb : 2≤a := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      let l := (cleanDigits a n).length
      let k := l-1
      let p := Nat.pow a k
      let q := n/p
      let r := q%a
      have hl : k+1=l := lastPred (cleanDigits a n) (cleanDigitsNonempty a n H)
      have he := lastValue a n hb (cleanDigitsNonempty a n H)
      intro deny
      apply Replay.exportedNegative
      intro power pair
      apply pair
      intro law drop
      exact law a n l k p q r ((nleIff _ _).mpr hb) H (digitLengthGraph power a n) hl
        ((nPowerIff power a k p).mpr rfl) ((ndivIff n p q).mpr rfl) ((nmodIff q a r).mpr rfl)
        (he.symm.trans deny)

theorem exactDrop : ∀ {b : Nat}, ∀ n : Nat, 1<b → ∀ (p : cleanDigits b n≠[]) (q : cleanDigits b (n/b)≠[]), (cleanDigits b n).getLast p=(cleanDigits b (n/b)).getLast q := by
  intro b n hb H G
  let z := n/b
  let k := (cleanDigits b z).length-1
  have hn : n≠0 := by intro e; cases e; exact H (cleanDigitsZero b)
  have hk := lastPred (cleanDigits b z) G
  have hi : (cleanDigits b n).length-1=k+1 := by
    rw [cleanDigitsStepEq hb (Nat.pos_of_ne_zero hn)]
    exact hk.symm
  let p := Nat.pow b k
  let p' := Nat.pow b (k+1)
  let q := z/p
  let q' := n/p'
  have eh := (lastValue b n hb H).trans (congrArg (fun t=>n/(Nat.pow b t)%b) hi)
  have et := lastValue b z hb G
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro power pair
  apply pair
  intro law drop
  have cert := drop b n z k p p' q q' (q'%b) (q%b) ((nleIff _ _).mpr hb)
    ((nPowerIff power b k p).mpr rfl) ((nPowerIff power b (k+1) p').mpr rfl)
    ((ndivIff n b z).mpr rfl) ((ndivIff z p q).mpr rfl) ((ndivIff n p' q').mpr rfl)
    ((nmodIff q' b (q'%b)).mpr rfl) ((nmodIff q b (q%b)).mpr rfl)
  exact deny (eh.trans (cert.trans et.symm))
end Peanlib.DigitLastExact
#print axioms Peanlib.DigitLastExact.exactNonzero
#print axioms Peanlib.DigitLastExact.exactDrop
