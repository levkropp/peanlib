import Global
namespace FixedBaseline

def insertExact (m : Manifest) (p : NameId × Key) : Option Manifest :=
  match lookup m p.1 with
  | none => some (p::m)
  | some k => if k=p.2 then some m else none

def mergeExact (a : Manifest) : Manifest → Option Manifest
  | [] => some a
  | p::ps => do
      let a' ← insertExact a p
      mergeExact a' ps

theorem lookup_cons (p : NameId × Key) (m : Manifest) (n : NameId) :
    lookup (p::m) n = if p.1=n then some p.2 else lookup m n := by
  cases p; rfl

theorem insert_preserve {m p next} (h : insertExact m p=some next)
    {n k} (hn : lookup m n=some k) : lookup next n=some k := by
  unfold insertExact at h
  split at h
  next he =>
    simp at h
    subst next
    rw [lookup_cons]
    split
    next e => subst n; rw [hn] at he; contradiction
    next => exact hn
  next =>
    split at h
    next => simp at h; subst next; exact hn
    next => contradiction

theorem insert_new {m p next} (h : insertExact m p=some next) :
    lookup next p.1=some p.2 := by
  unfold insertExact at h
  split at h
  next =>
    simp at h; subst next; simp [lookup_cons]
  next he =>
    split at h
    next e => simp at h; subst next; rw [he,e]
    next => contradiction

theorem insert_origin {m p next n k} (h : insertExact m p=some next)
    (hn : lookup next n=some k) : lookup m n=some k ∨ p=(n,k) := by
  unfold insertExact at h
  split at h
  next =>
    simp at h; subst next
    rw [lookup_cons] at hn
    split at hn
    next e =>
      have q := Option.some.inj hn
      right; cases p; simp_all
    next => exact Or.inl hn
  next =>
    split at h
    next => simp at h; subst next; exact Or.inl hn
    next => contradiction

theorem merge_preserve {a b merged} (h : mergeExact a b=some merged)
    {n k} (hn : lookup a n=some k) : lookup merged n=some k := by
  induction b generalizing a with
  | nil => simp [mergeExact] at h; subst merged; exact hn
  | cons x xs ih =>
    unfold mergeExact at h
    cases e : insertExact a x with
    | none => simp [e] at h
    | some a' => simp [e] at h; exact ih h (insert_preserve e hn)

theorem merge_right {a b merged} (h : mergeExact a b=some merged)
    {p} (hp : p∈b) : lookup merged p.1=some p.2 := by
  induction b generalizing a with
  | nil => simp at hp
  | cons x xs ih =>
    unfold mergeExact at h
    cases e : insertExact a x with
    | none => simp [e] at h
    | some a' =>
      simp [e] at h
      rcases List.mem_cons.mp hp with he|he
      · subst x; exact merge_preserve h (insert_new e)
      · exact ih h he

theorem merge_origin {a b merged n k} (h : mergeExact a b=some merged)
    (hn : lookup merged n=some k) : lookup a n=some k ∨ (n,k)∈b := by
  induction b generalizing a with
  | nil => simp [mergeExact] at h; subst merged; exact Or.inl hn
  | cons x xs ih =>
    unfold mergeExact at h
    cases e : insertExact a x with
    | none => simp [e] at h
    | some a' =>
      simp [e] at h
      rcases ih h with h'|h'
      · rcases insert_origin e h' with q|q
        · exact Or.inl q
        · exact Or.inr (List.mem_cons.mpr (Or.inl q.symm))
      · exact Or.inr (List.mem_cons_of_mem _ h')

theorem merge_conflict_impossible {a b merged n k l} (h : mergeExact a b=some merged)
    (ha : lookup a n=some k) (hb : (n,l)∈b) : k=l := by
  have x := merge_preserve h ha
  have y := merge_right h hb
  exact Option.some.inj (x.symm.trans y)

/-- Every merged identity comes exclusively from one of the independently
stock-authenticated fixed manifests; no candidate data participates. -/
theorem merge_stock_origin {a b merged : Manifest} {auth : NameId→Key→Prop}
    (ha : ∀ n k, (n,k)∈a → auth n k)
    (hb : ∀ n k, (n,k)∈b → auth n k)
    (hm : mergeExact a b=some merged)
    {n k} (hk : lookup merged n=some k) : auth n k := by
  rcases merge_origin hm hk with h|h
  · exact ha _ _ (lookup_member h)
  · exact hb _ _ h

#print axioms merge_preserve
#print axioms merge_right
#print axioms merge_conflict_impossible
#print axioms merge_stock_origin
end FixedBaseline

