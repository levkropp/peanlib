namespace Peanlib.ScopeListSum

abbrev GcdGraphPA (a b g : Nat) := NPair (DvdGraphPA g a)
  (NPair (DvdGraphPA g b) (∀ d : Nat,DvdGraphPA d a→DvdGraphPA d b→DvdGraphPA d g))
abbrev CopGraphPA := Peanlib.Compare.nCop
abbrev FiberForwardLaw := ∀ d q k : Nat,NLt 0 d→NLt k q→CopGraphPA q k→
  NPair (NLt (d*k) (d*q)) (GcdGraphPA (d*q) (d*k) d)
abbrev FiberReverseLaw := ∀ d q x : Nat,NLt 0 d→NLt x (d*q)→GcdGraphPA (d*q) x d→
  NEx (fun k=>NPair (d*k=x) (NPair (NLt k q) (CopGraphPA q k)))
abbrev GcdDivisorLaw := ∀ n x g : Nat,GcdGraphPA n x g→DvdGraphPA g n
abbrev FiberStrictLaw := ∀ d x k : Nat,NLt 0 d→NLt x k→NLt (d*x) (d*k)

def gcdTest (n d i : Nat) : Bool := decide (Nat.gcd n i=d)
def gcdFiber (n d : Nat) : List Nat := (List.range n).filter (gcdTest n d)
def coprimeList (n : Nat) : List Nat := (List.range n).filter (Peanlib.Compare.coprimeTest n)

theorem natFilterMem (p : Nat→Bool) (l : List Nat) (d : Nat) :
    d∈l.filter p ↔ d∈l ∧ p d=true := by
  induction l with
  | nil => exact ⟨fun h=>False.elim (by cases h),fun h=>False.elim (by cases h.1)⟩
  | cons a l ih =>
    rw [Peanlib.Compare.filteredHead]
    by_cases h:p a=true
    · rw [if_pos h]
      constructor
      · intro hm
        cases genericConsCases hm with
        | inl e => exact ⟨Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _),Eq.mpr (congrArg (fun x=>p x=true) e) h⟩
        | inr ht => exact ⟨List.Mem.tail _ (ih.mp ht).1,(ih.mp ht).2⟩
      · intro ⟨hm,hp⟩
        cases genericConsCases hm with
        | inl e => exact Eq.mpr (congrArg (fun x=>x∈a::l.filter p) e) (List.Mem.head _)
        | inr ht => exact List.Mem.tail _ (ih.mpr ⟨ht,hp⟩)
    · rw [if_neg h]
      constructor
      · intro hm
        exact ⟨List.Mem.tail _ (ih.mp hm).1,(ih.mp hm).2⟩
      · intro ⟨hm,hp⟩
        cases genericConsCases hm with
        | inl e => exact False.elim (h (Eq.mp (congrArg (fun x=>p x=true) e) hp))
        | inr ht => exact ih.mpr ⟨ht,hp⟩

theorem gcdFiberMem (n d x : Nat) : x∈gcdFiber n d ↔ x<n ∧ Nat.gcd n x=d := by
  unfold gcdFiber
  refine (natFilterMem _ _ _).trans ?_
  exact ⟨fun h=>⟨(cleanRangeMem n x).mp h.1,of_decide_eq_true h.2⟩,
    fun h=>⟨(cleanRangeMem n x).mpr h.1,decide_eq_true h.2⟩⟩

theorem coprimeListMem (n x : Nat) : x∈coprimeList n ↔ x<n ∧ Nat.Coprime n x := by
  unfold coprimeList
  refine (natFilterMem _ _ _).trans ?_
  exact ⟨fun h=>⟨(cleanRangeMem n x).mp h.1,of_decide_eq_true h.2⟩,
    fun h=>⟨(cleanRangeMem n x).mpr h.1,decide_eq_true h.2⟩⟩

theorem filterNatStrict (p : Nat→Bool) {l : List Nat} (h:l.Pairwise (·<·)) : (l.filter p).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [Peanlib.Compare.filteredHead]
    by_cases e:p a=true
    · rw [if_pos e]
      exact List.Pairwise.cons (fun x hx=>rel x ((natFilterMem p l x).mp hx).1) ih
    · rw [if_neg e]
      exact ih

theorem rangeStrictClean (strict : DivPairStrictLaw) (n : Nat) : (List.range n).Pairwise (·<·) :=
  Eq.mpr (congrArg (fun l : List Nat=>l.Pairwise (·<·)) (cleanRangeRange' n)) (divisorRangeStrict strict 0 n)

theorem valueGcdGraph (n x : Nat) : GcdGraphPA n x (Nat.gcd n x) :=
  (Peanlib.Compare.nGcdIff n x _).mpr rfl

theorem gcdFiberMap (strict : DivPairStrictLaw) (forward : FiberForwardLaw) (reverse : FiberReverseLaw)
    (mulStrict : FiberStrictLaw) (d q : Nat) (hd:0<d) :
    gcdFiber (d*q) d=(coprimeList q).map (d*·) := by
  apply ascendingNatExt
  · exact filterNatStrict _ (rangeStrictClean strict (d*q))
  · apply pairwiseMapValue (R:=fun a b : Nat=>a<b) (d*·)
    exact pairwiseOnMembers (filterNatStrict _ (rangeStrictClean strict q))
      (fun a b _ _ ha=> (nLtIff _ _).mp (mulStrict d a b ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr ha)))
  · intro x
    constructor
    · intro hx
      let : Decidable (x∈(coprimeList q).map (d*·)) := divListMemDecision x _
      apply Decidable.byContradiction
      intro bad
      have hm := (gcdFiberMem _ _ _).mp hx
      apply reverse d q x ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr hm.1)
        ((Peanlib.Compare.nGcdIff _ _ _).mpr hm.2.symm)
      intro k pair
      apply pair
      intro e rest
      apply rest
      intro hk hc
      have mem := (coprimeListMem q k).mpr ⟨(nLtIff _ _).mp hk,(Peanlib.Compare.nCoprimeIff _ _).mp hc⟩
      exact bad (Eq.mp (congrArg (fun t=>t∈(coprimeList q).map (d*·)) e) (genericMapMember (d*·) mem))
    · intro hx
      let : Decidable (x∈gcdFiber (d*q) d) := divListMemDecision x _
      apply Decidable.byContradiction
      intro bad
      obtain ⟨k,hk,e⟩ := genericMapOrigin (d*·) (coprimeList q) x hx
      have hm := (coprimeListMem q k).mp hk
      apply forward d q k ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr hm.1) ((Peanlib.Compare.nCoprimeIff _ _).mpr hm.2)
      intro bound gcd
      have mem := (gcdFiberMem _ _ _).mpr ⟨(nLtIff _ _).mp bound,((Peanlib.Compare.nGcdIff _ _ _).mp gcd).symm⟩
      exact bad (Eq.mpr (congrArg (fun t=>t∈gcdFiber (d*q) d) e) mem)

theorem totientFiberCount (strict : DivPairStrictLaw) (quotLaw : QuotProductLaw) (forward : FiberForwardLaw)
    (reverse : FiberReverseLaw) (mulStrict : FiberStrictLaw) (n d : Nat) (h:d∣n) :
    CleanPhi (n/d)=(gcdFiber n d).length := by
  by_cases hd:d=0
  · subst d
    obtain ⟨q,e⟩ := h
    have nz : n=0 := e.trans (Nat.zero_mul _)
    rw [nz]
    rfl
  · have e := quotLaw d n (n/d) (divisorDvdGraph h) (divisorQuotGraph n d)
    have listEq := gcdFiberMap strict forward reverse mulStrict d (n/d) (Nat.zero_lt_of_ne_zero hd)
    exact (sigmaMapLength (d*·) (coprimeList (n/d))).symm.trans
      ((congrArg List.length listEq).symm.trans (congrArg (fun t=>(gcdFiber t d).length) e))

end Peanlib.ScopeListSum
