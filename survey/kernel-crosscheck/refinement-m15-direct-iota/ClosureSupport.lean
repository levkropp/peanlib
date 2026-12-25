import BetaReadback
namespace SleanIota
open Lean4Lean

/-- Exact free de Bruijn argument read set of the independent VExpr core.
Under a binder the body's index i+1 corresponds to outer index i; index
zero is locally bound. This models the semantic requirement on source
vars_read/support_node/trim_node, not a proof of their concrete bit walk. -/
inductive Reads : VExpr → Nat → Prop where
  | bvar : Reads (.bvar i) i
  | appL : Reads f i → Reads (.app f a) i
  | appR : Reads a i → Reads (.app f a) i
  | lamDom : Reads A i → Reads (.lam A b) i
  | lamBody : Reads b (i+1) → Reads (.lam A b) i
  | piDom : Reads A i → Reads (.forallE A b) i
  | piBody : Reads b (i+1) → Reads (.forallE A b) i

/-- Any two source environment readbacks agreeing on all actually read
variables have the same closure denotation, even if unused slots differ or
are replaced by unread placeholders (as source trimming does). -/
theorem subst_reads_agree (e : VExpr) (s t : VExpr.Subst)
    (h : ∀ i, Reads e i → s i = t i) :
    e.subst s = e.subst t := by
  induction e generalizing s t with
  | bvar i => exact h i .bvar
  | sort _ => rfl
  | const n ls => rfl
  | app f a ihf iha =>
    simp only [VExpr.subst]
    rw [ihf s t (fun i hi => h i (.appL hi)),iha s t (fun i hi => h i (.appR hi))]
  | lam A b ihA ihb =>
    simp only [VExpr.subst]
    rw [ihA s t (fun i hi => h i (.lamDom hi))]
    congr 1
    exact ihb s.lift t.lift (fun i hi => by
      cases i with
      | zero => rfl
      | succ j => simp [VExpr.Subst.lift,h j (.lamBody hi)])
  | forallE A b ihA ihb =>
    simp only [VExpr.subst]
    rw [ihA s t (fun i hi => h i (.piDom hi))]
    congr 1
    exact ihb s.lift t.lift (fun i hi => by
      cases i with
      | zero => rfl
      | succ j => simp [VExpr.Subst.lift,h j (.piBody hi)])

/-- The actual source keeps a closed recursor rule's environment EMPTY,
irrespective of the caller's environment. Closedness here is exact semantic
non-read, not merely a trusted BitSet summary. -/
theorem closed_empty_readback (e : VExpr) (s : VExpr.Subst)
    (h : ∀ i, ¬ Reads e i) :
    e.subst s = e := by
  calc
    e.subst s = e.subst .id := subst_reads_agree e s .id (fun i hi => False.elim (h i hi))
    _ = e := VExpr.subst_id

#print axioms subst_reads_agree
#print axioms closed_empty_readback
end SleanIota