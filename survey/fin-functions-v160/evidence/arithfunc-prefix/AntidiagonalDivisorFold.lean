import PrimePowerDivisorFold
namespace Peanlib.AntidiagonalDivisorFold
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothCountExact Peanlib.PrimeDivisorFold Peanlib.PrimePowerDivisorFold
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
universe u

abbrev QuotProductLaw := ∀ n a q:Nat, QGraphPA n a q → NPair (DvdGraphPA a n→a*q=n) (a*q=n→DvdGraphPA a n)
abbrev QuotInvolutionLaw := ∀ n a q t:Nat, n≠0→DvdGraphPA a n→QGraphPA n a q→QGraphPA n q t→
    NPair (NLt 0 q) (NPair (DvdGraphPA q n) (NPair (NLe q n) (t=a)))
abbrev QuotStrictLaw := ∀ n a b x y:Nat, n≠0→NLt a b→DvdGraphPA a n→DvdGraphPA b n→QGraphPA n a x→QGraphPA n b y→NLt y x

def antiList (n:Nat) : List (Nat×Nat) := (List.range' 1 (n+1-1)).filterMap
  (fun x=>let y:=n/x; if x*y=n then some (x,y) else none)
def antiP {α:Type u} [CommMonoid α] (f:Nat→Nat→α) (l:List (Nat×Nat)) := (l.map (fun z=>f z.1 z.2)).prod
def antiS {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) (l:List (Nat×Nat)) := (l.map (fun z=>f z.1 z.2)).sum

theorem quotientProduct (law:QuotProductLaw) (n a:Nat) : a∣n ↔ a*(n/a)=n :=
  (nBiIff (nDvdIff _ _) Iff.rfl).mp (law n a (n/a) (quotGraphPA n a))

theorem pairFilter (law:QuotProductLaw) (n:Nat) (l:List Nat) :
    l.filterMap (fun x=>if x*(n/x)=n then some (x,n/x) else none) =
    (l.filter (fun d=>@decide (d∣n) (dvdDecisionCF d n))).map (fun x=>(x,n/x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.filterMap_cons]
    let _ : Decidable (a∣n) := dvdDecisionCF a n
    by_cases h:a∣n
    · have e := (quotientProduct law n a).mp h
      rw [if_pos e,List.filter_cons_of_pos (p:=fun d:Nat=>@decide (d∣n) (dvdDecisionCF d n)) (@decide_eq_true _ (dvdDecisionCF a n) h)]
      exact congrArg (List.cons (a,n/a)) ih
    · have e : a*(n/a)≠n := fun z=>h ((quotientProduct law n a).mpr z)
      have f : @decide (a∣n) (dvdDecisionCF a n) ≠ true := fun z=>h (@of_decide_eq_true _ (dvdDecisionCF a n) z)
      rw [if_neg e,List.filter_cons_of_neg (p:=fun d:Nat=>@decide (d∣n) (dvdDecisionCF d n)) f]
      exact ih

theorem antiListExact (law:QuotProductLaw) (n:Nat) : antiList n = (divList n).map (fun d=>(d,n/d)) :=
  pairFilter law n _

theorem mapPairCompose {α:Type u} (f:Nat×Nat→α) (g:Nat→Nat×Nat) (l:List Nat) :
    (l.map g).map f=l.map (fun d=>f (g d)) := by
  induction l with
  | nil=>rfl
  | cons d l ih=>exact congrArg (List.cons (f (g d))) ih

theorem antiProduct (law:QuotProductLaw) {α:Type u} [CommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiP f (antiList n)=foldP (fun i=>f i (n/i)) (divList n) :=
  (congrArg (antiP f) (antiListExact law n)).trans
    (congrArg (fun l:List α=>l.prod) (mapPairCompose (fun z=>f z.1 z.2) (fun d=>(d,n/d)) (divList n)))

theorem antiSum (law:QuotProductLaw) {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiS f (antiList n)=foldS (fun i=>f i (n/i)) (divList n) :=
  (congrArg (antiS f) (antiListExact law n)).trans
    (congrArg (fun l:List α=>l.sum) (mapPairCompose (fun z=>f z.1 z.2) (fun d=>(d,n/d)) (divList n)))

theorem quotientData (law:QuotInvolutionLaw) {n d:Nat} (hn:n≠0) (hd:d∈divList n) :
    n/d∈divList n ∧ n/(n/d)=d := by
  have h := law n d (n/d) (n/(n/d)) hn ((nDvdIff _ _).mpr ((divMem _ _).mp hd).2.2)
    (quotGraphPA n d) (quotGraphPA n (n/d))
  have native := (nAndIff (nLtIff _ _) (nAndIff (nDvdIff _ _) (nAndIff (nLeIff _ _) Iff.rfl))).mp h
  exact ⟨(divMem _ _).mpr ⟨native.1,native.2.2.1,native.2.1⟩,native.2.2.2⟩

theorem quotientStrict (law:QuotStrictLaw) {n a b:Nat} (hn:n≠0) (ha:a∈divList n) (hb:b∈divList n) (h:a<b) :
    n/b<n/a :=
  (nLtIff _ _).mp (law n a b (n/a) (n/b) hn ((nLtIff _ _).mpr h)
    ((nDvdIff _ _).mpr ((divMem _ _).mp ha).2.2)
    ((nDvdIff _ _).mpr ((divMem _ _).mp hb).2.2) (quotGraphPA n a) (quotGraphPA n b))

def revCF : List Nat→List Nat
  | []=>[]
  | a::l=>revCF l++[a]

theorem appMem (l r:List Nat) (x:Nat) : x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun e=>by cases e) id⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact .inl (.head _)
      | tail _ h=>exact (ih.mp h).elim (fun e=>.inl (.tail _ e)) Or.inr
    · intro h
      cases h with
      | inl h=>cases h with
        | head=>exact .head _
        | tail _ h=>exact .tail _ (ih.mpr (.inl h))
      | inr h=>exact .tail _ (ih.mpr (.inr h))

theorem revMem (l:List Nat) (x:Nat) : x∈revCF l ↔ x∈l := by
  induction l with
  | nil=>exact Iff.rfl
  | cons a l ih=>
    constructor
    · intro h
      cases (appMem (revCF l) [a] x).mp h with
      | inl h=>exact .tail _ (ih.mp h)
      | inr h=>cases h with
        | head=>exact .head _
        | tail _ h=>cases h
    · intro h
      apply (appMem (revCF l) [a] x).mpr
      cases h with
      | head=>exact .inr (.head _)
      | tail _ h=>exact .inl (ih.mpr h)

theorem snocOrdered (l:List Nat) (a:Nat) (h:List.Pairwise (·<·) l) (ltA:∀ b∈l,b<a) :
    List.Pairwise (·<·) (l++[a]) := by
  induction l with
  | nil=>exact .cons (fun b h=>by cases h) .nil
  | cons b l ih=>
    cases h with
    | cons rel tail=>
      apply List.Pairwise.cons
      · intro x hx
        cases (appMem l [a] x).mp hx with
        | inl h=>exact rel x h
        | inr h=>cases h with
          | head=>exact ltA b (.head _)
          | tail _ h=>cases h
      · exact ih tail (fun x hx=>ltA x (.tail _ hx))

theorem reverseDescending (l:List Nat) (h:List.Pairwise (fun a b:Nat=>b<a) l) :
    List.Pairwise (·<·) (revCF l) := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases h with
    | cons rel tail=>exact snocOrdered _ _ (ih tail) (fun b hb=>rel b ((revMem _ _).mp hb))

theorem quotientMapDesc (law:QuotStrictLaw) {n:Nat} (hn:n≠0) (l:List Nat)
    (h:List.Pairwise (·<·) l) (sub:∀ d∈l,d∈divList n) :
    List.Pairwise (fun a b:Nat=>b<a) (l.map (fun d=>n/d)) := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases h with
    | cons rel tail=>
      apply List.Pairwise.cons
      · intro q hq
        obtain ⟨b,hb,e⟩:=(mapMemIff _ _ _).mp hq
        exact Eq.mpr (congrArg (·<n/a) e)
          (quotientStrict law hn (sub a (.head _)) (sub b (.tail _ hb)) (rel b hb))
      · exact ih tail (fun d hd=>sub d (.tail _ hd))

theorem quotientMapMem (law:QuotInvolutionLaw) {n:Nat} (hn:n≠0) (q:Nat) :
    q∈(divList n).map (fun d=>n/d) ↔ q∈divList n := by
  constructor
  · intro h; obtain ⟨d,hd,e⟩:=(mapMemIff _ _ _).mp h
    exact e.symm ▸ (quotientData law hn hd).1
  · intro h
    have qd:=quotientData law hn h
    exact (mapMemIff _ _ _).mpr ⟨n/q,qd.1,qd.2.symm⟩

theorem quotientReversed (inv:QuotInvolutionLaw) (strict:QuotStrictLaw) (n:Nat) :
    revCF ((divList n).map (fun d=>n/d))=divList n := by
  by_cases hn:n=0
  · subst n; rfl
  apply orderedSame _ _ (reverseDescending _
    (quotientMapDesc strict hn _ (divOrdered n) (fun _ h=>h))) (divOrdered n)
  intro q
  exact (revMem _ _).trans (quotientMapMem inv hn q)

theorem foldPAppend {α:Type u} [CommMonoid α] (f:Nat→α) (l r:List Nat) :
    foldP f (l++r)=foldP f l*foldP f r := by
  induction l with
  | nil=>exact (one_mul _).symm
  | cons a l ih=>
    change f a*foldP f (l++r)=(f a*foldP f l)*foldP f r
    exact (congrArg (f a*·) ih).trans (mul_assoc _ _ _).symm
theorem foldSAppend {α:Type u} [AddCommMonoid α] (f:Nat→α) (l r:List Nat) :
    foldS f (l++r)=foldS f l+foldS f r := by
  induction l with
  | nil=>exact (zero_add _).symm
  | cons a l ih=>
    change f a+foldS f (l++r)=(f a+foldS f l)+foldS f r
    exact (congrArg (f a+·) ih).trans (add_assoc _ _ _).symm

theorem foldPRev {α:Type u} [CommMonoid α] (f:Nat→α) (l:List Nat) : foldP f (revCF l)=foldP f l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change foldP f (revCF l++[a])=f a*foldP f l
    exact (foldPAppend f _ _).trans ((congrArg₂ (·*·) ih (mul_one (f a))).trans (mul_comm _ _))
theorem foldSRev {α:Type u} [AddCommMonoid α] (f:Nat→α) (l:List Nat) : foldS f (revCF l)=foldS f l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change foldS f (revCF l++[a])=f a+foldS f l
    exact (foldSAppend f _ _).trans ((congrArg₂ (·+·) ih (add_zero (f a))).trans (add_comm _ _))

theorem quotientFoldP (inv:QuotInvolutionLaw) (strict:QuotStrictLaw) {α:Type u} [CommMonoid α] (n:Nat) (f:Nat→α) :
    foldP (fun d=>f (n/d)) (divList n)=foldP f (divList n) := by
  have mapped : foldP f ((divList n).map (fun d=>n/d))=foldP (fun d=>f (n/d)) (divList n) :=
    congrArg (fun l:List α=>l.prod) (mapCompose f (fun d=>n/d) (divList n))
  exact mapped.symm.trans ((foldPRev f _).symm.trans (congrArg (foldP f) (quotientReversed inv strict n)))

theorem quotientFoldS (inv:QuotInvolutionLaw) (strict:QuotStrictLaw) {α:Type u} [AddCommMonoid α] (n:Nat) (f:Nat→α) :
    foldS (fun d=>f (n/d)) (divList n)=foldS f (divList n) := by
  have mapped : foldS f ((divList n).map (fun d=>n/d))=foldS (fun d=>f (n/d)) (divList n) :=
    congrArg (fun l:List α=>l.sum) (mapCompose f (fun d=>n/d) (divList n))
  exact mapped.symm.trans ((foldSRev f _).symm.trans (congrArg (foldS f) (quotientReversed inv strict n)))

theorem mapEqOn {α:Type u} (f g:Nat→α) (l:List Nat) (h:∀ d∈l,f d=g d) : l.map f=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (h a (.head _)) (ih (fun d hd=>h d (.tail _ hd)))

theorem antiProductSwap (law:QuotProductLaw) (inv:QuotInvolutionLaw) (strict:QuotStrictLaw) {α:Type u} [CommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiP f (antiList n)=foldP (fun i=>f (n/i) i) (divList n) := by
  let g:=fun i=>f i (n/i)
  have step: foldP (fun i=>g (n/i)) (divList n)=foldP (fun i=>f (n/i) i) (divList n) := by
    apply congrArg (fun l:List α=>l.prod)
    apply mapEqOn
    intro d hd
    have hn:n≠0:=fun e=>by subst n; cases hd
    exact congrArg (f (n/d)) (quotientData inv hn hd).2
  exact (antiProduct law f).trans ((quotientFoldP inv strict n g).symm.trans step)

theorem antiSumSwap (law:QuotProductLaw) (inv:QuotInvolutionLaw) (strict:QuotStrictLaw) {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) {n:Nat} :
    antiS f (antiList n)=foldS (fun i=>f (n/i) i) (divList n) := by
  let g:=fun i=>f i (n/i)
  have step: foldS (fun i=>g (n/i)) (divList n)=foldS (fun i=>f (n/i) i) (divList n) := by
    apply congrArg (fun l:List α=>l.sum)
    apply mapEqOn
    intro d hd
    have hn:n≠0:=fun e=>by subst n; cases hd
    exact congrArg (f (n/d)) (quotientData inv hn hd).2
  exact (antiSum law f).trans ((quotientFoldS inv strict n g).symm.trans step)
end Peanlib.AntidiagonalDivisorFold
#print axioms Peanlib.AntidiagonalDivisorFold.antiProduct
#print axioms Peanlib.AntidiagonalDivisorFold.antiSum
#print axioms Peanlib.AntidiagonalDivisorFold.antiProductSwap
#print axioms Peanlib.AntidiagonalDivisorFold.antiSumSwap
#print axioms Peanlib.AntidiagonalDivisorFold.quotientFoldP
#print axioms Peanlib.AntidiagonalDivisorFold.quotientFoldS


