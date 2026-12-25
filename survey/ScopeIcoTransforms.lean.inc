namespace Peanlib.ScopeIco

theorem rangeStrideIndex (a d k i : Nat) (h : i < (List.range' a d k).length) :
    (List.range' a d k)[i] = a+k*i := by
  induction d generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    change i < (a :: List.range' (a+k) d k).length at h
    change (a :: List.range' (a+k) d k)[i] = a+k*i
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < (List.range' (a+k) d k).length := Nat.lt_of_succ_lt_succ h
      exact (ih (a+k) i h').trans <| (Nat.add_assoc a k (k*i)).trans <|
        (congrArg (fun n => a+n) (Nat.add_comm k (k*i))).trans <|
        congrArg (fun n => a+n) (Nat.mul_succ k i).symm

theorem listExt {α : Type u} (l r : List α) (hLen : l.length = r.length)
    (h : ∀ i (hi : i < l.length) (hj : i < r.length), l[i] = r[i]) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (Nat.noConfusion hLen)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hLen)
    | cons b r =>
      have he : a = b := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have ht : l = r := ih r (Nat.succ.inj hLen) (fun i hi hj =>
        h (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
      cases he
      cases ht
      rfl

theorem replicateLen {α : Type u} (a : α) (d : Nat) : (List.replicate d a).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

theorem replicateIndex {α : Type u} (a : α) (d i : Nat) (h : i < (List.replicate d a).length) :
    (List.replicate d a)[i] = a := by
  induction d generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem mapLen {α : Type u} {β : Type v} (f : α → β) (l : List α) : (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem mapIndex {α : Type u} {β : Type v} (f : α → β) (l : List α) (i : Nat)
    (h : i < (l.map f).length) (hi : i < l.length) : (l.map f)[i] = f l[i] := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hi)

theorem rangeAppend (a d e : Nat) : List.range' a d ++ List.range' (a+d) e = List.range' a (d+e) := by
  induction d generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih =>
    have he : a+d.succ = a.succ+d := (Nat.add_succ a d).trans (Nat.succ_add a d).symm
    rw [he, Nat.succ_add d e]
    change a :: (List.range' a.succ d ++ List.range' (a.succ+d) e) = a :: List.range' a.succ (d+e)
    exact congrArg (List.cons a) (ih a.succ)

theorem chainFromIndex {α : Type u} {R : α → α → Prop} (l : List α)
    (h : ∀ i (hi : i < l.length) (hj : i+1 < l.length), R l[i] l[i+1]) : l.IsChain R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      apply List.IsChain.cons_cons
      · exact h 0 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      · apply ih
        intro i hi hj
        exact h (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
end Peanlib.ScopeIco
