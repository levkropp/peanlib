import LTEPrimeView
import Mathlib.NumberTheory.PrimeCounting
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.ValuationView
open Peanlib.Compare

def PrimeBound (p : Nat) := 2 ≤ p ∧ ∀ m : Nat, 2 ≤ m → m < p → ¬ m ∣ p

theorem primeBoundIff (p : Nat) : primeNat p ↔ PrimeBound p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm ml md
    cases h.2 m md with
    | inl e =>
      rw [e] at hm
      exact Nat.not_lt_of_ge hm (show 1 < 2 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0)))
    | inr e => exact Nat.not_lt_of_ge (Nat.le_of_eq e.symm) ml
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · apply Or.inr
      apply Nat.le_antisymm (dvdSmaller hd (Nat.ne_of_gt (Nat.lt_of_succ_lt h.1)))
      apply Nat.le_of_not_gt
      intro dl
      have d0 : d ≠ 0 := fun e => by
        obtain ⟨k,hk⟩ := hd
        rw [e,Nat.zero_mul] at hk
        exact Nat.not_lt_of_ge (Nat.le_of_eq hk) (Nat.lt_of_succ_lt h.1)
      have d2 : 2 ≤ d := Nat.lt_of_le_of_ne (Nat.zero_lt_of_ne_zero d0) (fun h => h1 h.symm)
      exact h.2 d d2 dl hd

theorem loHiIff (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, hi > x → lo ≤ x → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) := by
  constructor
  · intro h x hx
    by_cases hl : lo ≤ hi
    · apply h (lo+x)
      · have t := Nat.add_lt_add_left hx lo
        rw [addSub hl] at t
        exact t
      · exact Nat.le_add_right _ _
    · have e := subZero (Nat.le_of_not_ge hl)
      rw [e] at hx
      exact False.elim (Nat.not_lt_zero _ hx)
  · intro h x hx hl
    have hlhi := Nat.le_trans hl (Nat.le_of_lt hx)
    have t : lo+(x-lo) < lo+(hi-lo) := by rw [addSub hl,addSub hlhi]; exact hx
    have u := h (x-lo) (Nat.lt_of_add_lt_add_left t)
    rw [addSub hl] at u
    exact u

theorem loHiIff' (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, lo ≤ x → x < hi → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) :=
  ⟨fun h => (loHiIff lo hi P).mp (fun x a b => h x b a),fun h x a b => (loHiIff lo hi P).mpr h x b a⟩

def cleanDvd (a n : Nat) : Decidable (a ∣ n) :=
  @decidable_of_decidable_of_iff (n%a=0) (a∣n) (instDecidableEqNat _ _) (dvdMod a n).symm

def cleanLoHi (lo hi : Nat) (P : Nat → Prop) [d : DecidablePred P] : Decidable (∀ x, lo ≤ x → x < hi → P x) :=
  @decidable_of_iff _ _ (loHiIff' lo hi P).symm (@Nat.decidableBallLT (hi-lo) (fun x _ => P (lo+x)) (fun n _ => d (lo+n)))

def boundDecision (p : Nat) : Decidable (PrimeBound p) :=
  @instDecidableAnd _ _ (Nat.decLe 2 p) (@cleanLoHi 2 p (fun m => ¬m ∣ p) (fun a => @instDecidableNot _ (cleanDvd a p)))

def primeDecision (p : Nat) : Decidable (primeNat p) := @decidable_of_iff' _ _ (primeBoundIff p) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (primeNat p) (primeDecision p) (padicValNat p n) 0

end Peanlib.ValuationView
namespace Peanlib.Compare
open Peanlib.ValuationView

def primeTest (n : Nat) : Bool := @decide (primeNat n) (primeDecision n)
def countBelow (n : Nat) : Nat := (List.range n).countP primeTest
def countLE (n : Nat) : Nat := countBelow n.succ

theorem countPGoAdd (p : Nat → Bool) (l : List Nat) (acc : Nat) :
    List.countP.go p l acc = List.countP.go p l 0 + acc := by
  induction l generalizing acc with
  | nil => exact (Nat.zero_add acc).symm
  | cons h t ih =>
    change (bif p h then List.countP.go p t (acc+1) else List.countP.go p t acc) =
      (bif p h then List.countP.go p t (0+1) else List.countP.go p t 0)+acc
    cases hp : p h with
    | false => exact ih acc
    | true =>
      change List.countP.go p t (acc+1)=List.countP.go p t 1+acc
      rw [ih (acc+1),ih 1]
      exact (congrArg (fun d => List.countP.go p t 0 + d) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm

theorem countPCons (p : Nat → Bool) (a : Nat) (l : List Nat) :
    List.countP p (a::l) = List.countP p l + if p a then 1 else 0 := by
  change (bif p a then List.countP.go p l (0+1) else List.countP.go p l 0) = List.countP.go p l 0 + if p a then 1 else 0
  cases hp : p a with
  | false => rfl
  | true => exact countPGoAdd p l 1

theorem countPFilter (p : Nat → Bool) (l : List Nat) : List.countP p l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [countPCons,ih,filteredHead]
      cases hp : p a with
      | false => rfl
      | true => rfl

theorem countBelowTally (n : Nat) : countBelow n = tally primeTest n :=
  (countPFilter primeTest _).trans (tallyLength primeTest n [])

theorem primeTestTrue (n : Nat) (h : primeNat n) : primeTest n=true :=
  @decide_eq_true (primeNat n) (primeDecision n) h

theorem primeTestFalse (n : Nat) (h : ¬primeNat n) : ¬primeTest n=true :=
  fun e => h (@of_decide_eq_true (primeNat n) (primeDecision n) e)

abbrev nPrimeCount (k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nPrime i → nCell a b i.succ x.succ)
        ((nPrime i → False) → nCell a b i.succ x))
      (nCell a b k z))
abbrev PrimeCountTotal := ∀ n, nEx (nPrimeCount n)

theorem readPrimeCount {k z : Nat} (trace : nPrimeCount k z) : z = tally primeTest k := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally primeTest i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      let : Decidable (primeNat i) := primeDecision i
      by_cases h : primeNat i
      · rw [if_pos (primeTestTrue i h)] at reject
        exact yes ((nPrimeIff _).mpr h) reject
      · rw [if_neg (primeTestFalse i h)] at reject
        exact no (fun c => h ((nPrimeIff _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nPrimeBelowIff (total : PrimeCountTotal) (n z : Nat) :
    nPrimeCount n z ↔ z=countBelow n :=
  ⟨fun h => (readPrimeCount h).trans (countBelowTally n).symm, fun e no => total n fun x h =>
    have eq : x=z := (readPrimeCount h).trans ((countBelowTally n).symm.trans e.symm)
    (eq ▸ h : nPrimeCount n z) no⟩

theorem nPrimeLEIff (total : PrimeCountTotal) (n z : Nat) :
    nPrimeCount n.succ z ↔ z=countLE n := nPrimeBelowIff total n.succ z

end Peanlib.Compare

namespace Peanlib.FactorizationView
open Peanlib.Compare Peanlib.ValuationView

def primeDecision (p : Nat) : Decidable (Peanlib.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((Peanlib.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

end Peanlib.FactorizationView

namespace Peanlib.PrimeCountingView
open Peanlib.Compare

def primeTest (n : Nat) : Bool := @decide (Peanlib.MathlibView.prime n) (Peanlib.FactorizationView.primeDecision n)
def countBelow (n : Nat) : Nat := (List.range n).countP primeTest
def countLE (n : Nat) : Nat := countBelow n.succ

theorem primeTestEq (n : Nat) : primeTest n=Peanlib.Compare.primeTest n := by
  unfold primeTest Peanlib.Compare.primeTest Peanlib.FactorizationView.primeDecision Peanlib.ValuationView.primeDecision
  cases Peanlib.ValuationView.boundDecision n <;> rfl

theorem listCountEq (l : List Nat) : l.countP primeTest = l.countP Peanlib.Compare.primeTest := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [countPCons,countPCons,ih,primeTestEq]

theorem countBelowEq (n : Nat) : countBelow n=Peanlib.Compare.countBelow n := listCountEq (List.range n)
theorem countLEEq (n : Nat) : countLE n=Peanlib.Compare.countLE n := countBelowEq n.succ

end Peanlib.PrimeCountingView

namespace Peanlib.Compare
abbrev PrimeCountBoundStep := ∀ n x f : Nat, nPrimeCount n x → nTrace (fun i z=>i.succ*z) n f →
    nEx fun m => nPair (nle m.succ (f+3)) (nPrimeCount m x.succ)
abbrev PrimeCountSurjLaws := nPair (nPrimeCount 0 0) (nPair (nPrimeCount 1 0) PrimeCountBoundStep)
abbrev FactorialTotal := ∀ n, nEx (nTrace (fun i z=>i.succ*z) n)

theorem primeCountBaseBelow (cert : PrimeCountSurjLaws) : nPrimeCount 0 0 :=
  fun no => cert (fun z _ => z no)

theorem primeCountBaseLE (cert : PrimeCountSurjLaws) : nPrimeCount 1 0 :=
  fun no => cert (fun _ tail => tail (fun z _ => z no))

theorem primeCountStepBound (cert : PrimeCountSurjLaws) : PrimeCountBoundStep :=
  fun n x f h g no => cert (fun _ tail => tail (fun _ step => step n x f h g no))

theorem countBelowConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countBelow n=r := by
  intro r
  induction r with
  | zero => exact ⟨0,((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm⟩
  | succ r ih =>
    obtain ⟨n,e⟩ := ih
    let f := facNat n
    have h : nPrimeCount n r := (nPrimeBelowIff total n r).mpr e.symm
    have g : nTrace (fun i z=>i.succ*z) n f := (nFactorialIff facTotal n f).mpr rfl
    have search := primeCountStepBound cert n r f h g
    letI : Stable (∃ m : Nat, m<f+3 ∧ r.succ=countBelow m) :=
      @boundedStable (fun m => r.succ=countBelow m) (fun m => ⟨Decidable.em (r.succ=countBelow m)⟩) (f+3)
    have found : ∃ m : Nat, m<f+3 ∧ r.succ=countBelow m :=
      (nExistsIff (fun m => nAndIff (nltIff m (f+3)) (nPrimeBelowIff total m r.succ))).mp search
    obtain ⟨m,_,hm⟩ := found
    exact ⟨m,hm.symm⟩

theorem countLEConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countLE n=r := by
  intro r
  obtain ⟨n,e⟩ := countBelowConstructiveSurj total facTotal cert r
  cases n with
  | zero =>
    have b : countBelow 0=0 := ((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm
    have z : countLE 0=0 := ((nPrimeLEIff total 0 0).mp (primeCountBaseLE cert)).symm
    exact ⟨0,z.trans (b.symm.trans e)⟩
  | succ n => exact ⟨n,e⟩

end Peanlib.Compare


namespace Peanlib.PrimeNthNative
open Peanlib.Compare Peanlib.ValuationView
abbrev nlt (a b : Nat) := nle a.succ b
abbrev B := nPrimeCount
abbrev Cutoff (n p : Nat) := ∀ q : Nat, nlt q p→∀ v : Nat, B q.succ v→nle v n
abbrev Nth (n p : Nat) := nPair (B p.succ n.succ) (Cutoff n p)
abbrev PrimeValue (n p : Nat) := nPair (nPrime p) (B p n)
abbrev CharLaw := ∀ n p : Nat, nPair (Nth n p→PrimeValue n p) (PrimeValue n p→Nth n p)
abbrev BoundedLaw := ∀ b x t : Nat, B b x→nlt t x→nEx fun p=>nPair (nlt p b) (PrimeValue t p)
abbrev TotalLaw := ∀ n : Nat,nEx fun p=>Nth n p
abbrev UniqueLaw := ∀ n p q : Nat,Nth n p→Nth n q→p=q
abbrev BoundLaw := ∀ n p : Nat,Nth n p→nle (n+2) p
abbrev Bundle := nPair PrimeCountTotal (nPair PrimeCountSurjLaws (nPair FactorialTotal (nPair CharLaw (nPair BoundedLaw (nPair TotalLaw (nPair UniqueLaw BoundLaw))))))

theorem countTotal (laws : Bundle) : PrimeCountTotal :=
  fun n no=>laws (fun t _=>t n no)
theorem surjLaws (laws : Bundle) : PrimeCountSurjLaws :=
  fun no=>laws (fun _ rest=>rest (fun s _=>s no))
theorem factorialTotal (laws : Bundle) : FactorialTotal :=
  fun n no=>laws (fun _ rest=>rest (fun _ rest=>rest (fun t _=>t n no)))

theorem charForward (laws : Bundle) {n p : Nat} (h : Nth n p) : PrimeValue n p :=
  fun no=>laws (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun c _=>c n p (fun f _=>f h no)))))

theorem charReverse (laws : Bundle) {n p : Nat} (h : PrimeValue n p) : Nth n p :=
  fun no=>laws (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun c _=>c n p (fun _ r=>r h no)))))

theorem boundedWitness (laws : Bundle) {b x t : Nat} (hb : B b x) (ht : nlt t x) :
    nEx fun p=>nPair (nlt p b) (PrimeValue t p) :=
  fun no=>laws (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun w _=>w b x t hb ht no)))))

theorem nthTotal (laws : Bundle) : TotalLaw :=
  fun n no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun t _=>t n no))))))

theorem nthUnique (laws : Bundle) {n p q : Nat} (h : Nth n p) (g : Nth n q) : p=q := by
  apply Decidable.byContradiction; intro deny
  apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro u _
  exact deny (u n p q h g)

theorem nthBound (laws : Bundle) {n p : Nat} (h : Nth n p) : nle (n+2) p :=
  fun no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ b=>b n p h no)))))))

theorem primeProjection (laws : Bundle) {n p : Nat} (h : Nth n p) : nPrime p :=
  fun no=>charForward laws h (fun v _=>v no)
theorem countProjection (laws : Bundle) {n p : Nat} (h : Nth n p) : B p n :=
  fun no=>charForward laws h (fun _ v=>v no)

-- Extract a witness from an explicit finite bound, not general DNE of an
-- existential over an unbounded domain.
theorem nthWitnessExists (laws : Bundle) (n : Nat) : ∃ p : Nat, Nth n p := by
  obtain ⟨b,hb⟩ := countBelowConstructiveSurj (countTotal laws) (factorialTotal laws) (surjLaws laws) n.succ
  have graph := (nPrimeBelowIff (countTotal laws) b n.succ).mpr hb.symm
  let P := fun p:Nat=>primeNat p ∧ n=countBelow p
  letI : ∀ p, Decidable (primeNat p) := primeDecision
  letI : Stable (∃ p:Nat,p<b∧P p) := @boundedStable P (fun p=>⟨Decidable.em (P p)⟩) b
  let witness := boundedWitness laws graph ((nltIff _ _).mpr (Nat.lt_succ_self n))
  have found : ∃ p:Nat,p<b∧primeNat p∧n=countBelow p :=
    (nExistsIff (fun p=>nAndIff (nltIff p b) (nAndIff (nPrimeIff p) (nPrimeBelowIff (countTotal laws) p n)))).mp witness
  obtain ⟨p,_,hp,hc⟩ := found
  exact ⟨p,charReverse laws (fun no=>no ((nPrimeIff p).mpr hp) ((nPrimeBelowIff (countTotal laws) p n).mpr hc))⟩

end Peanlib.PrimeNthNative
#print axioms Peanlib.PrimeNthNative.nthTotal
#print axioms Peanlib.PrimeNthNative.nthUnique
#print axioms Peanlib.PrimeNthNative.nthBound
#print axioms Peanlib.PrimeNthNative.nthWitnessExists
