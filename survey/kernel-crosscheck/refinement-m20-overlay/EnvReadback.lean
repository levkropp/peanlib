import Lean
namespace EnvReadback
def lookup (env : List α) (i : Nat) : Option α := env[i]?
theorem run_lookup (xs tail : List α) (i : Nat) :
    lookup (xs++tail) i =
      if i<xs.length then lookup xs i else lookup tail (i-xs.length) := by
  unfold lookup
  rw [List.getElem?_append]
theorem skip_lookup (xs tail : List α) (i : Nat) (h : xs.length≤i) :
    lookup (xs++tail) i = lookup tail (i-xs.length) :=
  List.getElem?_append_right h
theorem push_lookup (env : List α) (x : α) (i : Nat) :
    lookup (x::env) (i+1) = lookup env i := rfl
theorem frame_lookup (env vals : List α) (i : Nat) :
    lookup (vals.reverse++env) i =
      if i<vals.length then vals.reverse[i]? else env[i-vals.length]? := by
  simpa [lookup,List.length_reverse] using run_lookup vals.reverse env i
/-- Sparse frames store only marked values, in rank order; absent slots
    return unread, not some unrelated frame value. -/
def sparseLookup (mask : List Bool) (values : List α) (unread : α) (i : Nat) :
    Option α :=
  match mask,i with
  | [],_ => none
  | false::_,0 => some unread
  | true::_,0 => values.head?
  | false::ms,j+1 => sparseLookup ms values unread j
  | true::ms,j+1 => sparseLookup ms values.tail unread j
def rank (mask : List Bool) (i : Nat) : Nat := (mask.take i).count true
theorem sparse_rank_true (mask : List Bool) (values : List α) (unread : α)
    (i : Nat) (h : mask[i]? = some true) :
    sparseLookup mask values unread i = values[rank mask i]? := by
  induction mask generalizing values i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero =>
      simp at h
      subst b
      cases values <;> rfl
    | succ i =>
      simp at h
      cases b
      · simp [sparseLookup,rank]
        exact ih values i h
      · simp [sparseLookup]
        rw [ih values.tail i h]
        cases values <;> simp [rank,Nat.add_comm,Nat.succ_eq_add_one]
theorem sparse_unread (mask : List Bool) (values : List α) (unread : α)
    (i : Nat) (h : mask[i]? = some false) :
    sparseLookup mask values unread i = some unread := by
  induction mask generalizing values i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero => simp at h; subst b; rfl
    | succ i =>
      simp at h
      cases b
      · exact ih values i h
      · exact ih values.tail i h
/-- Independent reference expansion refuses a true bit without a value. -/
def expand (mask : List Bool) (values : List α) (unread : α) : Option (List α) :=
  match mask with
  | [] => some []
  | false::ms => (expand ms values unread).map (unread::·)
  | true::ms => do
    let v ← values.head?
    let tail ← expand ms values.tail unread
    return v::tail
theorem sparse_lookup_expansion (mask : List Bool) (values : List α) (unread : α)
    (expanded : List α) (h : expand mask values unread = some expanded)
    (i : Nat) :
    sparseLookup mask values unread i = expanded[i]? := by
  induction mask generalizing values expanded i with
  | nil =>
    simp [expand] at h
    subst expanded
    cases i <;> rfl
  | cons b bs ih =>
    cases b
    · cases he : expand bs values unread with
      | none => simp [expand,he] at h
      | some xs =>
        simp [expand,he] at h
        subst expanded
        cases i
        · rfl
        · exact ih values xs he _
    · cases values with
      | nil => simp [expand] at h
      | cons v vs =>
        cases he : expand bs vs unread with
        | none => simp [expand,he] at h
        | some xs =>
          simp [expand,he] at h
          subst expanded
          cases i
          · rfl
          · exact ih vs xs he _
end EnvReadback
#print axioms EnvReadback.run_lookup
#print axioms EnvReadback.skip_lookup
#print axioms EnvReadback.push_lookup
#print axioms EnvReadback.frame_lookup
#print axioms EnvReadback.sparse_rank_true
#print axioms EnvReadback.sparse_unread
#print axioms EnvReadback.sparse_lookup_expansion


