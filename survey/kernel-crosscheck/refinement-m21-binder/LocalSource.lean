import BinderSource
namespace SleanLocals
structure LocalState (α : Type) where
  all : List α
  openIds : List Nat
def add (s : LocalState α) (ty : α) : LocalState α × Nat :=
  (⟨s.all++[ty],s.openIds++[s.all.length]⟩,s.all.length)
def close (s : LocalState α) : LocalState α :=
  ⟨s.all,s.openIds.dropLast⟩

theorem add_fresh (s : LocalState α) (ty : α) (old : Nat) (h : old < s.all.length) :
    (add s ty).2 ≠ old := by simp [add]; omega

theorem add_old (s : LocalState α) (ty : α) (old : Nat) (h : old < s.all.length) :
    (add s ty).1.all[old]? = s.all[old]? := by
  simp [add,List.getElem?_append_left,h]

theorem add_read (s : LocalState α) (ty : α) :
    (add s ty).1.all[(add s ty).2]? = some ty := by
  simp [add]

theorem close_keeps_all (s : LocalState α) : (close s).all = s.all := rfl

theorem add_close (s : LocalState α) (ty : α) :
    (close (add s ty).1).openIds = s.openIds := by simp [add,close]

theorem no_reuse_after_close (s : LocalState α) (ty ty' : α) :
    (add (close (add s ty).1) ty').2 = (add s ty).2 + 1 := by
  simp [add,close]

/-- Bound.bind appends pair; replacing FVar chooses most recent matching
key (a reverse iterator). Existing pairs do not apply recursively to
the replacement itself. -/
def substVar (pairs : List (Nat×Nat)) (id : Nat) : Nat :=
  ((pairs.reverse.find? fun p => p.1 == id).map Prod.snd).getD id

theorem subst_new (pairs : List (Nat×Nat)) (id repl : Nat) :
    substVar (pairs++[(id,repl)]) id = repl := by
  simp [substVar,List.reverse_append]

theorem subst_other (pairs : List (Nat×Nat)) (id other repl : Nat) (h : other ≠ id) :
    substVar (pairs++[(other,repl)]) id = substVar pairs id := by
  simp [substVar,List.reverse_append,h]

/-- A value older than Bound.first may skip replacement only under actual
arena invariant: values name only older variables. Every replacement key is
at least first; no named id can equal any key. -/
theorem older_disjoint (first v : Nat) (pairs : List (Nat×Nat))
    (h : v < first) (keys : ∀ p ∈ pairs, first ≤ p.1) (id : Nat) (old : id ≤ v) :
    ∀ p ∈ pairs, p.1 ≠ id := by
  intro p hp he; have hkey:=keys p hp; simp [he] at hkey; omega

#print axioms add_fresh
#print axioms add_old
#print axioms add_read
#print axioms close_keeps_all
#print axioms add_close
#print axioms no_reuse_after_close
#print axioms subst_new
#print axioms subst_other
#print axioms older_disjoint
end SleanLocals