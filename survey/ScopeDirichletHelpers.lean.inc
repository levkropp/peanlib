namespace Peanlib.ScopeListSum
theorem divNatFilterPairwise (n : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    (divNatFilter n l).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true h]
      exact List.Pairwise.cons (fun x hx=>rel x ((divNatFilterMem n l x).mp hx).1) ih
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false h]
      exact ih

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

theorem genericConsCases {α : Type} {a p : α} {l : List α} (h:p∈a::l) : p=a∨p∈l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem pairwiseConsData {α : Type} {R : α→α→Prop} {a : α} {l : List α} (h : (a::l).Pairwise R) :
    (∀ x∈l,R a x) ∧ l.Pairwise R := by
  cases h with
  | cons rel hs => exact ⟨rel,hs⟩

theorem ascendingNatExt (l r : List Nat) (hl : l.Pairwise (·<·)) (hr : r.Pairwise (·<·))
    (h : ∀ p,p∈l↔p∈r) : l=r := by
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
        apply Decidable.byContradiction
        intro ne
        have al : a∈r := (genericConsCases ab).elim (fun e=>False.elim (ne e)) id
        have bl : b∈l := (genericConsCases ba).elim (fun e=>False.elim (ne e.symm)) id
        exact Nat.not_lt_of_ge (Nat.le_of_lt (rb.1 a al)) (la.1 b bl)
      subst b
      apply congrArg (List.cons a)
      apply ih r la.2 rb.2
      intro p
      constructor
      · intro hp
        have hm := (h p).mp (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (la.1 p hp) e.symm)
        | inr ht => exact ht
      · intro hp
        have hm := (h p).mpr (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (rb.1 p hp) e.symm)
        | inr ht => exact ht


end Peanlib.ScopeListSum
