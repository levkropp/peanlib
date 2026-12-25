namespace Peanlib.ScopeIco

theorem consMem {α : Type u} {x a : α} {l : List α} (h : x ∈ a::l) : x = a ∨ x ∈ l := by
  cases h with
  | head _ => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem singletonMem (x a : Nat) : x ∈ [a] ↔ x = a := by
  constructor
  · intro h
    cases consMem h with
    | inl e => exact e
    | inr h => cases h
  · intro h; cases h; exact .head []

theorem filterMem {α : Type u} (p : α → Bool) (l : List α) (x : α) :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    rw [List.filter.eq_2]
    cases e : p a with
    | false =>
      constructor
      · intro h
        let ⟨hm,ht⟩ := ih.mp h
        exact ⟨.tail a hm,ht⟩
      · intro h
        cases consMem h.1 with
        | inl q => exact False.elim (Bool.noConfusion (e.symm.trans (q ▸ h.2)))
        | inr h' => exact ih.mpr ⟨h',h.2⟩
    | true =>
      constructor
      · intro h
        cases consMem h with
        | inl q => exact ⟨q.symm ▸ (.head l), q.symm ▸ e⟩
        | inr h' =>
          let ⟨hm,ht⟩ := ih.mp h'
          exact ⟨.tail a hm,ht⟩
      · intro h
        cases consMem h.1 with
        | inl q => exact q.symm ▸ (.head (l.filter p))
        | inr h' => exact .tail a (ih.mpr ⟨h',h.2⟩)

theorem filterPairwise {α : Type u} {R : α → α → Prop} (p : α → Bool) (l : List α)
    (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have p' := List.pairwise_cons.mp h
    rw [List.filter.eq_2]
    cases e : p a with
    | false => exact ih p'.2
    | true => exact .cons (fun x hx => p'.1 x ((filterMem p l x).mp hx).1) (ih p'.2)

theorem sortedEq (l r : List Nat) (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (h : ∀ x : Nat, x ∈ l ↔ x ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have z : b ∈ ([] : List Nat) := (h b).mpr (.head r); cases z)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have z : a ∈ ([] : List Nat) := (h a).mp (.head l); cases z)
    | cons b r =>
      have p := List.pairwise_cons.mp hl
      have q := List.pairwise_cons.mp hr
      have e : a=b := by
        cases consMem ((h a).mp (.head l)) with
        | inl ha => exact ha
        | inr ha =>
          cases consMem ((h b).mpr (.head r)) with
          | inl hb => exact hb.symm
          | inr hb => exact False.elim (Nat.lt_asymm (p.1 b hb) (q.1 a ha))
      subst b
      have t : l=r := ih r p.2 q.2 (fun x =>
        ⟨fun hx => (consMem ((h x).mp (.tail a hx))).elim
          (fun he => False.elim (Nat.lt_irrefl a (he ▸ p.1 x hx))) id,
         fun hx => (consMem ((h x).mpr (.tail a hx))).elim
          (fun he => False.elim (Nat.lt_irrefl a (he ▸ q.1 x hx))) id⟩)
      exact congrArg (List.cons a) t

theorem icoOrder (a b : Nat) : (List.Ico a b).Pairwise (· < ·) := by
  apply pairwiseFromIndex
  intro i j hi hj hij
  rw [icoIndex a b i hi, icoIndex a b j hj]
  exact Nat.add_lt_add_left hij a

theorem filterLTGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => y<c) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ x<c := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (y<c)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (y<c)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem filterLEGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => c≤y) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ c≤x := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (c≤y)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (c≤y)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem filterLEBelowGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => y≤c) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ x≤c := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (y≤c)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (y≤c)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem minGraph (a b : Nat) : (a≤b → min a b = a) ∧ (b≤a → min a b = b) := by
  refine ⟨Nat.min_eq_left, ?_⟩
  intro h
  rw [Nat.min_def]
  by_cases h' : a≤b
  · exact (if_pos h').trans (Nat.le_antisymm h' h)
  · exact if_neg h'

theorem maxGraph (a b : Nat) : (a≤b → max a b = b) ∧ (b≤a → max a b = a) := by
  refine ⟨Nat.max_eq_right, ?_⟩
  intro h
  rw [Nat.max_def]
  by_cases h' : a≤b
  · exact (if_pos h').trans (Nat.le_antisymm h h')
  · exact if_neg h'

end Peanlib.ScopeIco

