namespace Peanlib.ScopeIco

theorem rangeNatLen (n : Nat) : (List.range n).length = n :=
  (congrArg List.length (List.range_eq_range' : List.range n = List.range' 0 n)).trans List.length_range'

theorem rangeNatIndex (n i : Nat) (h : i < (List.range n).length) : (List.range n)[i] = i := by
  have e : List.range n = List.range' 0 n := List.range_eq_range'
  have p : ∀ h' : i < (List.range' 0 n).length, (List.range' 0 n)[i] = i := fun h' =>
    (rangeIndex 0 n i h').trans (Nat.zero_add i)
  exact (e.symm ▸ p) h

theorem antiLen (n : Nat) : (List.Nat.antidiagonal n).length = n+1 :=
  (mapLen (fun i => (i,n-i)) (List.range (n+1))).trans (rangeNatLen (n+1))

theorem antiIndex (n i : Nat) (h : i < (List.Nat.antidiagonal n).length) :
    (List.Nat.antidiagonal n)[i] = (i,n-i) := by
  let f := fun i : Nat => (i,n-i)
  have h' : i < (List.range (n+1)).length := (mapLen f (List.range (n+1))) ▸ h
  exact (mapIndex f (List.range (n+1)) i h h').trans (congrArg f (rangeNatIndex (n+1) i h'))

theorem antiMemIndex (n x y : Nat) : (x,y) ∈ List.Nat.antidiagonal n ↔ x<n+1 ∧ y=n-x := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have g : (i,n-i) = (x,y) := (antiIndex n i hi).symm.trans he
    have gx : i = x := congrArg Prod.fst g
    have gy : n-i = y := congrArg Prod.snd g
    exact ⟨gx ▸ ((antiLen n) ▸ hi), gy.symm.trans (congrArg (fun k => n-k) gx)⟩
  · intro h
    have hi : x < (List.Nat.antidiagonal n).length := (antiLen n).symm ▸ h.1
    exact List.mem_iff_getElem.mpr ⟨x,hi,(antiIndex n x hi).trans (congrArg (Prod.mk x) h.2.symm)⟩

theorem subGraphIff (n i y : Nat) : ((i≤n → i+y=n) ∧ (n≤i → y=0)) ↔ y=n-i := by
  constructor
  · intro h
    cases Nat.le_total i n with
    | inl hi => exact (undo i y).symm.trans (congrArg (fun t => t-i) (h.1 hi))
    | inr hi => exact (h.2 hi).trans (subZero hi).symm
  · intro e; cases e; exact subGraph i n

theorem appendLen {α : Type u} (l r : List α) : (l++r).length = l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendLast {α : Type u} (l : List α) (a : α) (h : l.length < (l++[a]).length) :
    (l++[a])[l.length] = a := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih (Nat.lt_of_succ_lt_succ h)

theorem appendSingletonIndex {α : Type u} (l : List α) (a : α) (i : Nat)
    (h : i < (l++[a]).length) (e : i = l.length) : (l++[a])[i] = a := by
  cases e
  exact appendLast l a h

theorem antiLive (n i : Nat) (h : i < (List.Nat.antidiagonal n).length) : i < n.succ := by
  change i < n+1
  exact (antiLen n) ▸ h

end Peanlib.ScopeIco

