import GlobalIds
namespace BinderAlpha
open Lean

/-- Exact non-expression declaration payload. Each list preserves order; the
source writer maps all names/counters/flags, and the expression root list retains
type/value/recursor RHS positions. The schema's fields are not erased. -/
structure DeclMeta where
  kind : Nat
  names : List Name
  levelParams : List Name
  counts : List Nat
  flags : List Bool
  nestedNames : List (List Name)
  nestedCounts : List (List Nat)
  nestedFlags : List (List Bool)

structure Decl where
  header : DeclMeta
  roots : List Raw

structure DeclKey where
  header : DeclMeta
  rootIds : List Nat

def trees : List Raw → Trees
  | [] => .nil
  | a::as => .cons (tree a) (trees as)

inductive RootAlpha : List Raw → List Raw → Prop
  | nil : RootAlpha [] []
  | cons : Alpha a b → RootAlpha as bs → RootAlpha (a::as) (b::bs)

def DeclDenotes (g : List Desc) (k : DeclKey) (d : Decl) : Prop :=
  k.header=d.header ∧ DenotesChildren g k.rootIds (trees d.roots)

theorem trees_alpha {a b : List Raw} (h : trees a=trees b) : RootAlpha a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [trees,RootAlpha.nil]
  | cons a as ih =>
    cases b with
    | nil => simp [trees] at h
    | cons b bs =>
      simp [trees] at h
      exact .cons (tree_alpha h.1) (ih h.2)

theorem alpha_trees {a b : List Raw} (h : RootAlpha a b) : trees a=trees b := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [trees,alpha_tree h,ih]

/-- Equality of whole remapped declaration descriptors implies equality of all
non-expression metadata and pairwise alpha relation of every expression root. -/
theorem decl_same {g k a b} (ha : DeclDenotes g k a) (hb : DeclDenotes g k b) :
    a.header=b.header ∧ RootAlpha a.roots b.roots :=
  ⟨ha.1.symm.trans hb.1,trees_alpha (children_deterministic ha.2 hb.2)⟩

theorem decl_canonical {g k l a b} (u : UniqueDesc g)
    (ha : DeclDenotes g k a) (hb : DeclDenotes g l b) :
    k=l ↔ a.header=b.header ∧ RootAlpha a.roots b.roots := by
  constructor
  · intro h; subst l; exact decl_same ha hb
  · intro h
    have hm : k.header=l.header := ha.1.trans (h.1.trans hb.1.symm)
    have hr : k.rootIds=l.rootIds := children_unique u ha.2 (alpha_trees h.2 ▸ hb.2)
    cases k; cases l
    simp_all

theorem root_measure {α : Type} (f : Raw→α) (preserves : ∀ a b, Alpha a b → f a=f b)
    {as bs : List Raw} (h : RootAlpha as bs) : as.map f=bs.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [preserves _ _ h,ih]

theorem decl_dependency_identity {g k a b} (ha : DeclDenotes g k a) (hb : DeclDenotes g k b) :
    a.header=b.header ∧ a.roots.map dependencies=b.roots.map dependencies ∧
      a.roots.map looseRange=b.roots.map looseRange ∧ a.roots.map levels=b.roots.map levels := by
  obtain ⟨m,r⟩ := decl_same ha hb
  exact ⟨m,root_measure dependencies (fun _ _ => alpha_dependencies) r,
    root_measure looseRange (fun _ _ => alpha_looseRange) r,
    root_measure levels (fun _ _ => alpha_levels) r⟩

#print axioms decl_canonical
#print axioms decl_dependency_identity
end BinderAlpha

