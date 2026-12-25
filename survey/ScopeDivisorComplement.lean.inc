namespace Peanlib.ScopeListSum

abbrev QuotProductLaw := ∀ d n q : Nat,DvdGraphPA d n→QGraphPA n d q→d*q=n

theorem divisorFilterPairMap (law : QuotProductLaw) (n : Nat) (l : List Nat) :
    divisorFilter n l=(divNatFilter n l).map (fun d=>(d,n/d)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [divisorFilterStep,divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · have prod := law a n (n/a) (divisorDvdGraph h) (divisorQuotGraph n a)
      have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
      rw [if_pos prod,e]
      exact congrArg (List.cons (a,n/a)) ih
    · have prod : a*(n/a)≠n := fun e=>h ⟨n/a,e.symm⟩
      have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
      rw [if_neg prod,e]
      exact ih

theorem divisorPairMapEq (law : QuotProductLaw) (n : Nat) :
    divisorPairList n=(divisorNatList n).map (fun d=>(d,n/d)) :=
  divisorFilterPairMap law n (List.range' 1 n)

theorem sigmaMapComp {α β γ : Type} (f : α→β) (g : β→γ) (l : List α) :
    (l.map f).map g=l.map (fun a=>g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (g (f a))) ih

theorem sigmaMapId {α : Type} (l : List α) : l.map id=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem sigmaMapAppend {α β : Type} (f : α→β) (l r : List α) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem sigmaMapReverse {α β : Type} (f : α→β) (l : List α) : l.reverse.map f=(l.map f).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairReverseCons,sigmaMapAppend]
    change l.reverse.map f++[f a]=((f a)::l.map f).reverse
    rw [pairReverseCons]
    exact congrArg (·++[f a]) ih

theorem divisorPairFstProjection (law : QuotProductLaw) (n : Nat) :
    (divisorPairList n).map Prod.fst=divisorNatList n :=
  (congrArg (List.map Prod.fst) (divisorPairMapEq law n)).trans
    ((sigmaMapComp (fun d : Nat=>(d,n/d)) Prod.fst (divisorNatList n)).trans (sigmaMapId _))

theorem divisorPairSwapFstProjection (law : QuotProductLaw) (n : Nat) :
    ((divisorPairList n).map Prod.swap).map Prod.fst=(divisorNatList n).map (fun d=>n/d) := by
  have e := congrArg (fun l : List DivPair=>(l.map Prod.swap).map Prod.fst) (divisorPairMapEq law n)
  exact e.trans ((congrArg (List.map Prod.fst) (sigmaMapComp (fun d : Nat=>(d,n/d)) Prod.swap (divisorNatList n))).trans
    (sigmaMapComp (fun d : Nat=>(n/d,d)) Prod.fst (divisorNatList n)))

theorem divisorComplementReverse (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (law : QuotProductLaw) (n : Nat) :
    (divisorNatList n).reverse=(divisorNatList n).map (fun d=>n/d) := by
  have a := congrArg List.reverse (divisorPairFstProjection law n)
  exact a.symm.trans ((sigmaMapReverse Prod.fst (divisorPairList n)).symm.trans
    ((congrArg (List.map Prod.fst) (divisorPairReverseIdentity strict bounds active order swapLaw n)).trans (divisorPairSwapFstProjection law n)))

theorem sigmaSumReverse (l : List Nat) : sumNat l.reverse=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairReverseCons,sigmaSumAppend]
    change sumNat l.reverse+(a+0)=a+sumNat l
    exact (congrArg₂ Nat.add ih (Nat.add_zero a)).trans (Nat.add_comm _ a)

theorem divisorSigmaComplement (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (law : QuotProductLaw) (k n : Nat) :
    divisorSigma k n=sumNat ((divisorNatList n).map (fun d=>Nat.pow (n/d) k)) := by
  let l := divisorNatList n
  let f := fun d : Nat=>Nat.pow d k
  have e := divisorComplementReverse strict bounds active order swapLaw law n
  exact (sigmaSumReverse (l.map f)).symm.trans
    ((congrArg sumNat (sigmaMapReverse f l).symm).trans
      ((congrArg (fun r=>sumNat (r.map f)) e).trans
        (congrArg sumNat (sigmaMapComp (fun d : Nat=>n/d) f l))))

theorem twoDistinctListLength (l : List Nat) (a b : Nat) (ha:a∈l) (hb:b∈l) (hne:a≠b) : 2≤l.length := by
  cases l with
  | nil => cases ha
  | cons c l =>
    cases l with
    | nil =>
      have ea : a=c := by cases ha with
        | head => rfl
        | tail _ h => cases h
      have eb : b=c := by cases hb with
        | head => rfl
        | tail _ h => cases h
      exact False.elim (hne (ea.trans eb.symm))
    | cons d l => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem divisorCardOneIff (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (self : SelfDvdLaw) (n : Nat) :
    (divisorNatList n).length=1 ↔ n=1 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    have n0 : n≠0 := by intro e; subst n; exact Nat.noConfusion h
    have len := twoDistinctListLength (divisorNatList n) n 1 (divScalarSelfMem bounds self n n0) (divScalarOneMem bounds one n n0) ne
    exact Nat.not_le_of_gt (show 1<2 from Nat.lt_succ_self _) (Eq.mp (congrArg (Nat.le 2) h) len)
  · intro h; subst n; exact congrArg List.length (divisorListOne one)

def divisorSup (n : Nat) : Nat := ((divisorNatList n).map id).foldr Nat.max 0

theorem sigmaMaxEqLeftOfNotLe (a b : Nat) (h : ¬ a≤b) : Nat.max a b=a := by
  change (if a≤b then b else a)=a
  exact if_neg h

theorem maxFoldUpper (l : List Nat) (n : Nat) (h : ∀ d∈l,d≤n) : l.foldr Nat.max 0≤n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change max a (l.foldr Nat.max 0)≤n
    have v := ih (fun d hd=>h d (List.Mem.tail a hd))
    by_cases e:a≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (fun t=>t≤n) (Nat.max_eq_right e)) v
    · exact Eq.mpr (congrArg (fun t=>t≤n) (sigmaMaxEqLeftOfNotLe _ _ e)) (h a (List.Mem.head _))

theorem maxFoldMember {l : List Nat} {d : Nat} (h:d∈l) : d≤l.foldr Nat.max 0 := by
  induction h with
  | head l =>
    change d≤max d (l.foldr Nat.max 0)
    by_cases e:d≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (Nat.le d) (Nat.max_eq_right e)) e
    · exact Eq.mpr (congrArg (Nat.le d) (sigmaMaxEqLeftOfNotLe _ _ e)) (Nat.le_refl _)
  | @tail a l h ih =>
    change d≤max a (l.foldr Nat.max 0)
    by_cases e:a≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (Nat.le d) (Nat.max_eq_right e)) ih
    · have upper := Nat.le_of_not_ge e
      exact Eq.mpr (congrArg (Nat.le d) (sigmaMaxEqLeftOfNotLe _ _ e)) (Nat.le_trans ih upper)

theorem divisorSupValue (bounds : DivScalarBoundsLaw) (self : SelfDvdLaw) (n : Nat) : divisorSup n=n := by
  unfold divisorSup
  apply Nat.le_antisymm
  · apply maxFoldUpper
    intro d hm
    obtain ⟨x,hx,e⟩ := sigmaMapOrigin id _ hm
    exact Eq.mpr (congrArg (fun t=>t≤n) e) (divNatPosBound hx).2.1
  · by_cases hn:n=0
    · subst n; exact Nat.zero_le _
    · exact maxFoldMember (sigmaMapMember id (divScalarSelfMem bounds self n hn))

end Peanlib.ScopeListSum

