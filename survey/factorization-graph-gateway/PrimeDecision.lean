import GatewayCompare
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
#print axioms Peanlib.ValuationView.primeBoundIff
#print axioms Peanlib.ValuationView.loHiIff'
#print axioms Peanlib.ValuationView.cleanDvd
#print axioms Peanlib.ValuationView.cleanLoHi
#print axioms Peanlib.ValuationView.primeDecision
#print axioms Peanlib.ValuationView.scalarFactor
