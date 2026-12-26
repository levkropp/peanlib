import Normalize
namespace RustNorm
open KernelLevels RustConst
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem source_kind : parseCommented ExactNorm.kindRust NormGrammar.kindRust=true := by rfl

/-- Actual is_norm_lt source with the structured name comparator left as its
real supplied ordering. Numeric NameId order is deliberately not assumed. -/
def sourceLt (nameLess : Nat→Nat→Bool) (a b : Level) : Bool :=
  if a==b then false
  else if (toOffset a).1!=(toOffset b).1 then
    if kind (toOffset a).1 != kind (toOffset b).1 then kind (toOffset a).1<kind (toOffset b).1
    else match _h : (toOffset a).1,(toOffset b).1 with
      | .param x,.param y | .mvar x,.mvar y => nameLess x y
      | .max a1 b1,.max a2 b2 | .imax a1 b1,.imax a2 b2 =>
        if a1 != a2 then sourceLt nameLess a1 a2 else sourceLt nameLess b1 b2
      | _,_ => false
  else (toOffset a).2<(toOffset b).2
termination_by sizeOf a
decreasing_by
  all_goals have := sizeOf_toOffset a 0; simp only [_h,Level.max.sizeOf_spec,Level.imax.sizeOf_spec] at this;omega

theorem actual_explicit_cmp (nameLess : Nat→Nat→Bool) (a b : Level)
    (ha : isExplicit a=true) (hb : isExplicit b=true) :
    sourceLt nameLess a b=decide ((toOffset a).2<(toOffset b).2) := by
  unfold sourceLt
  split
  · rename_i he
    have he' := beq_iff_eq.mp he
    subst b
    simp
  · have same : (toOffset a).1=(toOffset b).1 := by rw [isExplicit_base ha,isExplicit_base hb]
    simp [same]

def comparatorSorted (nameLess : Nat→Nat→Bool) (xs : List Level) : Prop :=
  xs.Pairwise (fun a b=>sourceLt nameLess b a=false)

theorem comparator_explicit_order (cmp : Nat→Nat→Bool) (xs : List Level)
    (h : comparatorSorted cmp xs) : xs.Pairwise ExplicitLE := by
  apply List.Pairwise.imp ?_ h
  intro a b hba ha hb
  have he := actual_explicit_cmp cmp b a hb ha
  rw [hba] at he
  have hn : ¬(toOffset b).2<(toOffset a).2 := by
    intro hh
    simp [hh] at he
  omega

/-- Ordinary sort_by contract is now sufficient: no hidden premise that its
name ordering is the same as the mathematical numeric-name model or that
normalization is already sound. Actual Rust library sorting execution remains
a lower-level program correspondence obligation. -/
def nativeSorter (nameLess : Nat→Nat→Bool) (sort : List Level→List Level)
    (perm : ∀ xs,(sort xs).Perm xs)
    (order : ∀ xs,comparatorSorted nameLess (sort xs)) : Sorter :=
  ⟨sort,perm,fun xs=>comparator_explicit_order _ _ (order xs)⟩

theorem actual_order_normalization (cmp : Nat→Nat→Bool) (sort : List Level→List Level)
    (perm : ∀ xs,(sort xs).Perm xs) (order : ∀ xs,comparatorSorted cmp (sort xs))
    (ρ : Values) (l : Level) :
    (normalizeWith (nativeSorter cmp sort perm order) l).eval ρ=l.eval ρ :=
  normalize_with_sound _ _ _

#print axioms source_kind
#print axioms actual_explicit_cmp
#print axioms comparator_explicit_order
#print axioms actual_order_normalization
end RustNorm
