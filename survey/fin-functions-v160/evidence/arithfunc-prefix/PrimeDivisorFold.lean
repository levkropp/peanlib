import SmoothRange
import Mathlib.NumberTheory.Divisors
namespace Peanlib.PrimeDivisorFold
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothCountExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
universe u

def dvdDecisionCF (a b:Nat) : Decidable (a∣b) :=
  @decidable_of_iff' _ _ (dvdMod a b) (Nat.decEq (b%a) 0)
def divList (n:Nat) := (List.range' 1 (n+1-1)).filter (fun d=>@decide (d∣n) (dvdDecisionCF d n))
def propList (n:Nat) := (List.range' 1 (n-1)).filter (fun d=>@decide (d∣n) (dvdDecisionCF d n))
def foldP {α:Type u} [CommMonoid α] (f:Nat→α) (l:List Nat) := (l.map f).prod
def foldS {α:Type u} [AddCommMonoid α] (f:Nat→α) (l:List Nat) := (l.map f).sum

abbrev PrimeLowerLaw := ∀ p:Nat, PrimePA p → NLt 1 p
abbrev ProperPA (p d:Nat) := NPair (NLe 1 d) (NPair (NLt d p) (DvdGraphPA d p))
abbrev FullPA (p d:Nat) := NPair (NLe 1 d) (NPair (NLe d p) (DvdGraphPA d p))
abbrev ProperLaw := ∀ p d:Nat, PrimePA p → NPair (ProperPA p d → d=1) (d=1 → ProperPA p d)
abbrev FullLaw := ∀ p d:Nat, PrimePA p → NPair (FullPA p d → (d≠1→d=p)) ((d≠1→d=p) → FullPA p d)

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

theorem properMem (n d:Nat) (hn:0<n) : d∈propList n ↔ 1≤d ∧ d<n ∧ d∣n := by
  have e : 1+(n-1)=n := by
    cases n with
    | zero=>exact (Nat.not_lt_zero _ hn).elim
    | succ n=>exact Nat.add_comm 1 n
  unfold propList
  constructor
  · intro h
    have h := (filterMember (fun d=>@decide (d∣n) (dvdDecisionCF d n)) _ d).mp h
    have b := (divisorRangeMem 1 (n-1) d).mp h.1
    exact ⟨b.1,Eq.mp (congrArg (d<·) e) b.2,@of_decide_eq_true _ (dvdDecisionCF d n) h.2⟩
  · intro h
    apply (filterMember (fun d=>@decide (d∣n) (dvdDecisionCF d n)) _ d).mpr
    exact ⟨(divisorRangeMem 1 (n-1) d).mpr ⟨h.1,Eq.mpr (congrArg (d<·) e) h.2.1⟩,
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
theorem properOrdered (n:Nat) : List.Pairwise (·<·) (propList n) :=
  filterOrdered _ _ (rangeOrdered _ _)

theorem headLe {a b:Nat} {l:List Nat} (h:List.Pairwise (·<·) (a::l)) (m:b∈a::l) : a≤b := by
  cases h with
  | cons rel _=>
    cases m with
    | head=>exact Nat.le_refl _
    | tail _ m=>exact Nat.le_of_lt (rel _ m)

theorem orderedSame (l r:List Nat) (hl:List.Pairwise (·<·) l) (hr:List.Pairwise (·<·) r)
    (m:∀ x:Nat,x∈l ↔ x∈r) : l=r := by
  induction l generalizing r with
  | nil=>
    cases r with
    | nil=>rfl
    | cons b r=>have h := (m b).mpr (List.Mem.head _); cases h
  | cons a l ih=>
    cases r with
    | nil=>have h := (m a).mp (List.Mem.head _); cases h
    | cons b r=>
      have ab := headLe hl ((m b).mpr (.head _))
      have ba := headLe hr ((m a).mp (.head _))
      have e:a=b := Nat.le_antisymm ab ba
      subst b
      cases hl with
      | cons lrel lt=>
        cases hr with
        | cons rrel rt=>
          have tailMem : ∀ x:Nat,x∈l ↔ x∈r := by
            intro x
            constructor
            · intro hx
              have z := (m x).mp (.tail a hx)
              cases z with
              | head=>exact (Nat.not_lt_of_ge (Nat.le_refl _) (lrel _ hx)).elim
              | tail _ z=>exact z
            · intro hx
              have z := (m x).mpr (.tail a hx)
              cases z with
              | head=>exact (Nat.not_lt_of_ge (Nat.le_refl _) (rrel _ hx)).elim
              | tail _ z=>exact z
          exact congrArg (List.cons a) (ih r lt rt tailMem)

theorem propMembership (low:PrimeLowerLaw) (law:ProperLaw) {p:Nat} (hp:factorPrime p) (d:Nat) :
    d∈propList p ↔ d=1 := by
  have pr := primePAFromValue p hp
  have ppos := Nat.lt_trans (Nat.zero_lt_succ 0) ((nLtIff _ _).mp (low p pr))
  exact (properMem p d ppos).trans ((nBiIff
    (nAndIff (nLeIff _ _) (nAndIff (nLtIff _ _) (nDvdIff _ _))) Iff.rfl).mp (law p d pr))

theorem divMembership (law:FullLaw) {p:Nat} (hp:factorPrime p) (d:Nat) :
    d∈divList p ↔ d=1 ∨ d=p := by
  have h := (divMem p d).trans ((nBiIff
    (nAndIff (nLeIff _ _) (nAndIff (nLeIff _ _) (nDvdIff _ _))) Iff.rfl).mp (law p d (primePAFromValue p hp)))
  exact h.trans ⟨fun z=>by
    by_cases e:d=1
    · exact .inl e
    · exact .inr (z e),
    fun z neq=>z.elim (fun e=>(neq e).elim) id⟩

theorem properPrimeList (low:PrimeLowerLaw) (law:ProperLaw) {p:Nat} (hp:factorPrime p) :
    propList p=[1] := by
  apply orderedSame _ _ (properOrdered _) (.cons (fun _ h=>by cases h) .nil)
  intro d
  exact (propMembership low law hp d).trans ⟨fun e=>e.symm ▸ List.Mem.head [],fun h=>by
    cases h with
    | head=>rfl
    | tail _ h=>cases h⟩

theorem divPrimeList (low:PrimeLowerLaw) (law:FullLaw) {p:Nat} (hp:factorPrime p) :
    divList p=[1,p] := by
  have h1p := (nLtIff _ _).mp (low p (primePAFromValue p hp))
  have ordered : List.Pairwise (·<·) ([1,p]:List Nat) := by
    refine .cons ?_ (.cons (fun _ h=>by cases h) .nil)
    intro d h
    cases h with
    | head=>exact h1p
    | tail _ h=>cases h
  apply orderedSame _ _ (divOrdered _) ordered
  intro d
  exact (divMembership law hp d).trans ⟨fun e=>e.elim
    (fun h=>h.symm ▸ List.Mem.head [p])
    (fun h=>h.symm ▸ List.Mem.tail 1 (List.Mem.head [])),fun h=>by
      cases h with
      | head=>exact .inl rfl
      | tail _ h=>cases h with
        | head=>exact .inr rfl
        | tail _ h=>cases h⟩

theorem primeProperProduct (low:PrimeLowerLaw) (law:ProperLaw) {α:Type u} [CommMonoid α] {p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldP f (propList p)=f 1 :=
  (congrArg (foldP f) (properPrimeList low law hp)).trans (mul_one _)
theorem primeProduct (low:PrimeLowerLaw) (law:FullLaw) {α:Type u} [CommMonoid α] {p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldP f (divList p)=f p*f 1 :=
  (congrArg (foldP f) (divPrimeList low law hp)).trans
    ((congrArg (f 1*·) (mul_one (f p))).trans (mul_comm _ _))
theorem primeProperSum (low:PrimeLowerLaw) (law:ProperLaw) {α:Type u} [AddCommMonoid α] {p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldS f (propList p)=f 1 :=
  (congrArg (foldS f) (properPrimeList low law hp)).trans (add_zero _)
theorem primeSum (low:PrimeLowerLaw) (law:FullLaw) {α:Type u} [AddCommMonoid α] {p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldS f (divList p)=f p+f 1 :=
  (congrArg (foldS f) (divPrimeList low law hp)).trans
    ((congrArg (f 1+·) (add_zero (f p))).trans (add_comm _ _))
end Peanlib.PrimeDivisorFold
#print axioms Peanlib.PrimeDivisorFold.primeProperProduct
#print axioms Peanlib.PrimeDivisorFold.primeProduct
#print axioms Peanlib.PrimeDivisorFold.primeProperSum
#print axioms Peanlib.PrimeDivisorFold.primeSum

