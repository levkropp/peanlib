import SimpleGen
namespace RustRec
set_option maxHeartbeats 8000000
universe u v

/-- Independent stock metatheory realization of an arbitrary constructor
label set with finitely many direct recursive fields per constructor.
The inductive is the ordinary least well-founded W-type. This is not
Lean4Lean's admitted general inductive formation definition. -/
inductive WShape (C : Type u) (arity : C→Nat) : Type u where
  | node (c : C) (children : Fin (arity c)→WShape C arity)

abbrev Family (C : Type u) (arity : C→Nat) :=
  WShape C arity→Sort v

noncomputable def eliminate {C : Type u} {arity : C→Nat}
    (P : Family C arity)
    (minor : ∀ (c : C) (children : Fin (arity c)→WShape C arity),
      (∀ i,P (children i))→P (.node c children))
    (t : WShape C arity) : P t :=
  WShape.rec minor t

/-- Ordinary generated rule is semantically genuine in the independent
stock model for every arity and arbitrary dependent motive. Not a presumed
axiom added for each generated rule. -/
theorem eliminate_rule {C : Type u} {arity : C→Nat}
    (P : Family C arity)
    (minor : ∀ (c : C) (children : Fin (arity c)→WShape C arity),
      (∀ i,P (children i))→P (.node c children))
    (c : C) (children : Fin (arity c)→WShape C arity) :
    eliminate P minor (.node c children)=minor c children (fun i=>eliminate P minor (children i)) := rfl

/-- Explicit field tuple/list correspondence used by ordinary nonnested
constructors; no extra induction hypothesis belongs to non-existent slot. -/
def fieldOrder (n : Nat) : List (Fin n) := List.finRange n

theorem field_order_length (n : Nat) : (fieldOrder n).length=n := by simp [fieldOrder]
theorem field_order_at (n i : Nat) (h : i<n) :
    (fieldOrder n)[i]'(by simpa [field_order_length] using h)=⟨i,h⟩ := by
  simp [fieldOrder]

/-- Independent finite sequence of field indices from actual generated
source de Bruijn representation; reversing by binder position recovers
the original oldest-first field ordering exactly. -/
def fieldIndex (n i : Nat) := n-1-i
theorem field_index_exact (n i : Nat) (h : i<n) : fieldIndex n i<n ∧ n-1-fieldIndex n i=i := by
  unfold fieldIndex
  omega

/-- Every source ordinary recursive result corresponds to the exact field
slot: its dependent semantic type is P(child_i). This does not presume a
separate generated term type-check for arbitrary native source. -/
noncomputable def recursiveField {C : Type u} {arity : C→Nat}
    (P : Family C arity)
    (minor : ∀ (c : C) (children : Fin (arity c)→WShape C arity),
      (∀ i,P (children i))→P (.node c children))
    (c : C) (children : Fin (arity c)→WShape C arity)
    (i : Fin (arity c)) : P (children i) :=
  eliminate P minor (children i)

theorem eliminate_rule_fields {C : Type u} {arity : C→Nat}
    (P : Family C arity)
    (minor : ∀ (c : C) (children : Fin (arity c)→WShape C arity),
      (∀ i,P (children i))→P (.node c children))
    (c : C) (children : Fin (arity c)→WShape C arity) :
    eliminate P minor (.node c children)=minor c children (recursiveField P minor c children) := rfl

#print axioms eliminate_rule
#print axioms field_order_length
#print axioms field_order_at
#print axioms field_index_exact
#print axioms eliminate_rule_fields
end RustRec
