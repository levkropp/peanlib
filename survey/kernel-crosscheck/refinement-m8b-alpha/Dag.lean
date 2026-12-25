import Alpha
namespace BinderAlpha
open Lean

/-- A descriptor payload preserves the exact constructor tag and semantic fields.
It never contains decorative binder names. Child references are in exact order. -/
inductive Label where
  | bvar (i : Nat)
  | sort (u : Level)
  | const (n : Name) (ls : List Level)
  | app | lam (bi : BinderInfo) | pi (bi : BinderInfo) | letE (nd : Bool)
  | proj (n : Name) (i : Nat)
  | nat (n : Nat)
  | emptyMeta
  | nameAnon | nameStr (s : String) | nameNum (n : Nat)
  | levelZero | levelSucc | levelMax | levelIMax | levelParam (n : Name) | levelMVar (id : LMVarId)
structure Desc where
  label : Label
  children : List Nat

mutual
inductive Tree where
  | node (label : Label) (children : Trees)
inductive Trees where
  | nil
  | cons (tree : Tree) (tail : Trees)
end

def tree : Raw → Tree
  | .bvar i => .node (.bvar i) .nil
  | .sort l => .node (.sort l) .nil
  | .const n ls => .node (.const n ls) .nil
  | .app f a => .node .app (.cons (tree f) (.cons (tree a) .nil))
  | .lam _ a b bi => .node (.lam bi) (.cons (tree a) (.cons (tree b) .nil))
  | .pi _ a b bi => .node (.pi bi) (.cons (tree a) (.cons (tree b) .nil))
  | .letE _ a v b nd => .node (.letE nd) (.cons (tree a) (.cons (tree v) (.cons (tree b) .nil)))
  | .proj n i e => .node (.proj n i) (.cons (tree e) .nil)
  | .nat n => .node (.nat n) .nil
  | .emptyMeta e => .node .emptyMeta (.cons (tree e) .nil)

theorem alpha_tree {a b : Raw} (h : Alpha a b) : tree a=tree b := by
  induction h <;> simp_all [tree]

theorem tree_alpha {a b : Raw} (h : tree a=tree b) : Alpha a b := by
  induction a generalizing b <;> cases b <;> simp [tree] at h
  all_goals
    first
    | obtain rfl := h; constructor
    | obtain ⟨rfl,rfl⟩ := h; constructor
    | rcases h with ⟨ea,eb⟩; constructor <;> solve_by_elim
    | rcases h with ⟨rfl,ea,eb⟩; constructor <;> solve_by_elim
    | rcases h with ⟨rfl,ea,ev,eb⟩; constructor <;> solve_by_elim
    | rcases h with ⟨⟨rfl,rfl⟩,ee⟩; constructor; solve_by_elim
    | constructor; solve_by_elim

/-- A typed append-only canonical interner's exact table relation. Its runtime
HashMap chooses an index, but the proof uses extensional exact descriptor equality,
not any injectivity property of a hash function. -/
def UniqueDesc (g : List Desc) : Prop :=
  ∀ (i j : Nat) (d : Desc), g[i]? = some d → g[j]? = some d → i=j

mutual
inductive Denotes (g : List Desc) : Nat → Tree → Prop
  | node : g[i]? = some ⟨label,cs⟩ →
      DenotesChildren g cs ts → Denotes g i (.node label ts)
inductive DenotesChildren (g : List Desc) : List Nat → Trees → Prop
  | nil : DenotesChildren g [] .nil
  | cons : Denotes g i t → DenotesChildren g is ts →
      DenotesChildren g (i::is) (.cons t ts)
end

mutual
theorem denotes_deterministic {g i a b} (h : Denotes g i a) (k : Denotes g i b) : a=b := by
  cases h with
  | node hlookup hc =>
    cases k with
    | node klookup kc =>
      have e := Option.some.inj (hlookup.symm.trans klookup)
      cases e
      congr 1
      exact children_deterministic hc kc
termination_by sizeOf a

theorem children_deterministic {g is a b}
    (h : DenotesChildren g is a) (k : DenotesChildren g is b) : a=b := by
  cases h with
  | nil => cases k; rfl
  | cons hd tl =>
    cases k with
    | cons kd kl =>
      rw [denotes_deterministic hd kd, children_deterministic tl kl]
termination_by sizeOf a
end

mutual
theorem denotes_unique {g i j t} (u : UniqueDesc g) (h : Denotes g i t) (k : Denotes g j t) : i=j := by
  cases h with
  | node hlookup hc =>
    cases k with
    | node klookup kc =>
      have e := children_unique u hc kc
      cases e
      exact u _ _ _ hlookup klookup
termination_by sizeOf t

theorem children_unique {g is js ts} (u : UniqueDesc g)
    (h : DenotesChildren g is ts) (k : DenotesChildren g js ts) : is=js := by
  cases h with
  | nil => cases k; rfl
  | cons hd tl =>
    cases k with
    | cons kd kl =>
      rw [denotes_unique u hd kd, children_unique u tl kl]
termination_by sizeOf ts
end

theorem canonical_id_iff_alpha {g i j a b} (u : UniqueDesc g)
    (h : Denotes g i (tree a)) (k : Denotes g j (tree b)) :
    i=j ↔ Alpha a b := by
  constructor
  · intro e; subst j; exact tree_alpha (denotes_deterministic h k)
  · intro e; exact denotes_unique u h (alpha_tree e ▸ k)

#print axioms tree_alpha
#print axioms denotes_deterministic
#print axioms denotes_unique
#print axioms canonical_id_iff_alpha
end BinderAlpha

