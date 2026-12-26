import ArithPrimeFold
import Mathlib.NumberTheory.Divisors
namespace Peanlib.ArithExpansion
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithPrimeFold
universe u
theorem divisorRangeUpperEq (a k : Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))

theorem divisorRangeMem (a k x : Nat) : x∈List.range' a k ↔ a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 (Eq.mp (congrArg (Nat.lt x) (Nat.add_zero a)) h.2))
  | succ k ih =>
    change x∈a::List.range' (a+1) k ↔ a≤x ∧ x<a+(k+1)
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨Nat.le_refl _,Nat.add_lt_add_left (Nat.zero_lt_succ k) x⟩
      | tail _ hm =>
        have h := (ih (a+1)).mp hm
        exact ⟨Nat.le_trans (Nat.le_succ a) h.1,Eq.mp (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩
    · intro h
      by_cases e:x=a
      · exact Eq.mpr (congrArg (fun t=>t∈a::List.range' (a+1) k) e) (List.Mem.head _)
      · exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun h=>e h.symm),
          Eq.mpr (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩)


theorem filterMember (f:Nat→Bool) (l:List Nat) (d:Nat) : d∈l.filter f ↔ d∈l ∧ f d=true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro H
        cases H with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ H => exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hD := H.2
        cases H.1 with
        | head => exact List.Mem.head _
        | tail _ H => exact List.Mem.tail _ (ih.mpr ⟨H,hD⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro H; exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hd := H.2
        cases H.1 with
        | head => exact False.elim (h hd)
        | tail _ H => exact ih.mpr ⟨H,hd⟩


def dvdDecisionCF (a b:Nat) : Decidable (a∣b) :=
  @decidable_of_iff' _ _ (dvdMod a b) (Nat.decEq (b%a) 0)
def divList (n:Nat) := (List.range' 1 (n+1-1)).filter (fun d=>@decide (d∣n) (dvdDecisionCF d n))

def foldP {α:Type u} [CommMonoid α] (f:Nat→α) (l:List Nat) := (l.map f).prod
def foldS {α:Type u} [AddCommMonoid α] (f:Nat→α) (l:List Nat) := (l.map f).sum


theorem divMem (n d:Nat) : d∈divList n ↔ 1≤d ∧ d≤n ∧ d∣n := by
  unfold divList
  constructor
  · intro h
    have e := (filterMember (fun d=>@decide (d∣n) (dvdDecisionCF d n)) _ d).mp h
    have b := (divisorRangeMem 1 (n+1-1) d).mp e.1
    have lt : d<n+1 := Eq.mp (congrArg (d<·) (Nat.add_comm 1 n)) b.2
    exact ⟨b.1,Nat.le_of_lt_succ lt,@of_decide_eq_true _ (dvdDecisionCF d n) e.2⟩
  · intro h
    apply (filterMember (fun d=>@decide (d∣n) (dvdDecisionCF d n)) _ d).mpr
    exact ⟨(divisorRangeMem 1 (n+1-1) d).mpr
      ⟨h.1,Eq.mpr (congrArg (d<·) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le h.2.1)⟩,
      @decide_eq_true _ (dvdDecisionCF d n) h.2.2⟩


theorem rangeOrdered (a n:Nat) : List.Pairwise (·<·) (List.range' a n) := by
  induction n generalizing a with
  | zero=>exact .nil
  | succ n ih=>exact .cons (fun b hb=>(divisorRangeMem (a+1) n b).mp hb |>.1) (ih (a+1))

theorem filterOrdered (f:Nat→Bool) (l:List Nat) (h:List.Pairwise (·<·) l) : List.Pairwise (·<·) (l.filter f) := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases h with
    | cons rel tail=>
      by_cases e:f a=true
      · rw [List.filter_cons_of_pos e]
        exact .cons (fun b hb=>rel b ((filterMember f l b).mp hb).1) (ih tail)
      · rw [List.filter_cons_of_neg e]
        exact ih tail

theorem divOrdered (n:Nat) : List.Pairwise (·<·) (divList n) :=
  filterOrdered _ _ (rangeOrdered _ _)

def antiList (n:Nat) : List (Nat×Nat) := (List.range' 1 (n+1-1)).filterMap
  (fun x=>let y:=n/x; if x*y=n then some (x,y) else none)
def antiP {α:Type u} [CommMonoid α] (f:Nat→Nat→α) (l:List (Nat×Nat)) := (l.map (fun z=>f z.1 z.2)).prod
def antiS {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) (l:List (Nat×Nat)) := (l.map (fun z=>f z.1 z.2)).sum


abbrev QuotLaw := ∀ n a : Nat, a∣n ↔ a*(n/a)=n
theorem pairFilter (law:QuotLaw) (n:Nat) (l:List Nat) :
    l.filterMap (fun x=>if x*(n/x)=n then some (x,n/x) else none) =
    (l.filter (fun d=>@decide (d∣n) (dvdDecisionCF d n))).map (fun x=>(x,n/x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.filterMap_cons]
    let _ : Decidable (a∣n) := dvdDecisionCF a n
    by_cases h:a∣n
    · have e := (law n a).mp h
      rw [if_pos e,List.filter_cons_of_pos (p:=fun d:Nat=>@decide (d∣n) (dvdDecisionCF d n)) (@decide_eq_true _ (dvdDecisionCF a n) h)]
      exact congrArg (List.cons (a,n/a)) ih
    · have e : a*(n/a)≠n := fun z=>h ((law n a).mpr z)
      have f : @decide (a∣n) (dvdDecisionCF a n) ≠ true := fun z=>h (@of_decide_eq_true _ (dvdDecisionCF a n) z)
      rw [if_neg e,List.filter_cons_of_neg (p:=fun d:Nat=>@decide (d∣n) (dvdDecisionCF d n)) f]
      exact ih

theorem antiListExact (law:QuotLaw) (n:Nat) : antiList n = (divList n).map (fun d=>(d,n/d)) :=
  pairFilter law n _

theorem mapPairCompose {α:Type u} (f:Nat×Nat→α) (g:Nat→Nat×Nat) (l:List Nat) :
    (l.map g).map f=l.map (fun d=>f (g d)) := by
  induction l with
  | nil=>rfl
  | cons d l ih=>exact congrArg (List.cons (f (g d))) ih

theorem antiProduct (law:QuotLaw) {α:Type u} [CommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiP f (antiList n)=foldP (fun i=>f i (n/i)) (divList n) :=
  (congrArg (antiP f) (antiListExact law n)).trans
    (congrArg (fun l:List α=>l.prod) (mapPairCompose (fun z=>f z.1 z.2) (fun d=>(d,n/d)) (divList n)))

theorem antiSum (law:QuotLaw) {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiS f (antiList n)=foldS (fun i=>f i (n/i)) (divList n) :=
  (congrArg (antiS f) (antiListExact law n)).trans
    (congrArg (fun l:List α=>l.sum) (mapPairCompose (fun z=>f z.1 z.2) (fun d=>(d,n/d)) (divList n)))


end Peanlib.ArithExpansion
