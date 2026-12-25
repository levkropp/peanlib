import Intern
namespace BinderAlpha
open Lean

def nameTree : Name → Tree
  | .anonymous => .node .nameAnon .nil
  | .str p s => .node (.nameStr s) (.cons (nameTree p) .nil)
  | .num p n => .node (.nameNum n) (.cons (nameTree p) .nil)

theorem nameTree_injective {a b : Name} (h : nameTree a=nameTree b) : a=b := by
  induction a generalizing b <;> cases b <;> simp [nameTree] at h
  all_goals
    first
    | rfl
    | rcases h with ⟨rfl,e⟩; congr; solve_by_elim

def levelTree : Level → Tree
  | .zero => .node .levelZero .nil
  | .succ a => .node .levelSucc (.cons (levelTree a) .nil)
  | .max a b => .node .levelMax (.cons (levelTree a) (.cons (levelTree b) .nil))
  | .imax a b => .node .levelIMax (.cons (levelTree a) (.cons (levelTree b) .nil))
  | .param n => .node (.levelParam n) .nil
  | .mvar id => .node (.levelMVar id) .nil

theorem levelTree_injective {a b : Level} (h : levelTree a=levelTree b) : a=b := by
  induction a generalizing b <;> cases b <;> simp [levelTree] at h
  all_goals
    first
    | rfl
    | obtain rfl := h; rfl
    | rcases h with ⟨ea,eb⟩; congr <;> solve_by_elim
    | congr; solve_by_elim

theorem name_id_exact {g i j a b} (u : UniqueDesc g)
    (ha : Denotes g i (nameTree a)) (hb : Denotes g j (nameTree b)) :
    i=j ↔ a=b := by
  constructor
  · intro e; subst j; exact nameTree_injective (denotes_deterministic ha hb)
  · intro e; subst b; exact denotes_unique u ha hb

theorem level_id_exact {g i j a b} (u : UniqueDesc g)
    (ha : Denotes g i (levelTree a)) (hb : Denotes g j (levelTree b)) : i=j ↔ a=b := by
  constructor
  · intro e; subst j; exact levelTree_injective (denotes_deterministic ha hb)
  · intro e; subst b; exact denotes_unique u ha hb

#print axioms name_id_exact
#print axioms level_id_exact
end BinderAlpha

