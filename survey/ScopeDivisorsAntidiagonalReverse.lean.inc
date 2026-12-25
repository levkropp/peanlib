namespace Peanlib.ScopeListSum

theorem finiteGetMem {α : Type} (l : List α) (i : Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail a (ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

theorem pairwiseFiniteGet {α : Type} {R : α→α→Prop} {l : List α} (h : l.Pairwise R) :
    ∀ (i j : Fin l.length), i.val<j.val→R (l.get i) (l.get j) := by
  induction h with
  | nil => intro i j h; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | @cons a l rel hs ih =>
    intro i j hij
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl _ hij)
      | succ j => exact rel _ (finiteGetMem l ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)

theorem genericMapOrigin {α β : Type} (f : α→β) (l : List α) (p : β) (h:p∈l.map f) :
    ∃ a,a∈l ∧ p=f a := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ hm =>
      obtain ⟨x,hx,e⟩ := ih hm
      exact ⟨x,List.Mem.tail a hx,e⟩

theorem genericMapMember {α β : Type} (f : α→β) {l : List α} {p : α} (h:p∈l) : f p∈l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail a hm ih => exact List.Mem.tail (f a) ih

theorem pairwiseMapValue {α β : Type} {R : β→β→Prop} (f : α→β) {l : List α}
    (h : l.Pairwise (fun a b=>R (f a) (f b))) : (l.map f).Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    apply List.Pairwise.cons
    · intro b hb
      obtain ⟨x,hx,e⟩ := genericMapOrigin f l b hb
      exact Eq.mpr (congrArg (R (f a)) e) (rel x hx)
    · exact ih

theorem genericAppendLeft {α : Type} {l : List α} (r : List α) {x : α} (h:x∈l) : x∈l++r := by
  induction h with
  | head => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail a ih

theorem genericAppendRight {α : Type} (l : List α) {r : List α} {x : α} (h:x∈r) : x∈l++r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem genericAppendCases {α : Type} {l r : List α} {p : α} (h:p∈l++r) : p∈l∨p∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl ht => exact Or.inl (List.Mem.tail a ht)
      | inr ht => exact Or.inr ht

theorem genericConsCases {α : Type} {a p : α} {l : List α} (h:p∈a::l) : p=a∨p∈l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem pairAppendAssoc {α : Type} (l r s : List α) : (l++r)++s=l++(r++s) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem pairReverseAuxAppend {α : Type} (l r : List α) : l.reverseAux r=l.reverseAux []++r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change l.reverseAux (a::r)=l.reverseAux [a]++r
    exact (ih (a::r)).trans ((pairAppendAssoc (l.reverseAux []) [a] r).symm.trans
      (congrArg (fun t=>t++r) (ih [a]).symm))

theorem pairReverseCons {α : Type} (a : α) (l : List α) : (a::l).reverse=l.reverse++[a] :=
  pairReverseAuxAppend l [a]

theorem genericReverseMem {α : Type} (p : α) (l : List α) : p∈l.reverse ↔ p∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [pairReverseCons]
    constructor
    · intro h
      cases genericAppendCases h with
      | inl h => exact List.Mem.tail a (ih.mp h)
      | inr h =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ h => cases h
    · intro h
      cases h with
      | head => exact genericAppendRight l.reverse (List.Mem.head [])
      | tail _ h => exact genericAppendLeft [a] (ih.mpr h)

theorem pairwiseAppendLast {α : Type} {R : α→α→Prop} {l : List α} (a : α)
    (h : l.Pairwise R) (all : ∀ x∈l,R x a) : (l++[a]).Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | @cons b l rel hs ih =>
    apply List.Pairwise.cons
    · intro x hm
      cases genericAppendCases hm with
      | inl hm => exact rel x hm
      | inr hm =>
        cases hm with
        | head => exact all b (List.Mem.head _)
        | tail _ hm => cases hm
    · exact ih (fun x hx=>all x (List.Mem.tail b hx))

theorem pairwiseReverseValue {α : Type} {R : α→α→Prop} {l : List α} (h : l.Pairwise R) :
    l.reverse.Pairwise (fun a b=>R b a) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [pairReverseCons]
    exact pairwiseAppendLast a ih (fun x hx=>rel x ((genericReverseMem x l).mp hx))

theorem pairwiseConsData {α : Type} {R : α→α→Prop} {a : α} {l : List α} (h : (a::l).Pairwise R) :
    (∀ x∈l,R a x) ∧ l.Pairwise R := by
  cases h with
  | cons rel hs => exact ⟨rel,hs⟩

theorem descendingPairsExt (l r : List DivPair)
    (hl : l.Pairwise (fun a b=>b.1<a.1)) (hr : r.Pairwise (fun a b=>b.1<a.1))
    (h : ∀ p : DivPair,p∈l↔p∈r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have e := (h b).mpr (List.Mem.head _); cases e)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have e := (h a).mp (List.Mem.head _); cases e)
    | cons b r =>
      have la := pairwiseConsData hl
      have rb := pairwiseConsData hr
      have ab := (h a).mp (List.Mem.head _)
      have ba := (h b).mpr (List.Mem.head _)
      have e : a=b := by
        let : Decidable (a=b) := pairEqDecision a b
        apply Decidable.byContradiction
        intro ne
        have al : a∈r := (genericConsCases ab).elim (fun e=>False.elim (ne e)) id
        have bl : b∈l := (genericConsCases ba).elim (fun e=>False.elim (ne e.symm)) id
        exact Nat.not_lt_of_ge (Nat.le_of_lt (la.1 b bl)) (rb.1 a al)
      subst b
      apply congrArg (List.cons a)
      apply ih r la.2 rb.2
      intro p
      constructor
      · intro hp
        have hm := (h p).mp (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (la.1 p hp) (congrArg Prod.fst e))
        | inr ht => exact ht
      · intro hp
        have hm := (h p).mpr (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (rb.1 p hp) (congrArg Prod.fst e))
        | inr ht => exact ht

theorem divisorPairReverseIdentity (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (n : Nat) :
    (divisorPairList n).reverse=(divisorPairList n).map Prod.swap := by
  apply descendingPairsExt
  · exact pairwiseReverseValue (divisorPairFirstStrict strict n)
  · exact pairwiseMapValue Prod.swap (divisorPairSecondStrict strict active order n)
  · intro p
    constructor
    · intro h
      have hm := (divisorPairSwapMem bounds active swapLaw n p).mpr ((genericReverseMem p _).mp h)
      have ht := genericMapMember Prod.swap hm
      cases p; exact ht
    · intro h
      obtain ⟨a,ha,e⟩ := genericMapOrigin Prod.swap _ p h
      subst p
      exact (genericReverseMem a.swap _).mpr ((divisorPairSwapMem bounds active swapLaw n a).mpr ha)

end Peanlib.ScopeListSum

