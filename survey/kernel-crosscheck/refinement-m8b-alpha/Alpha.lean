import Lean
namespace BinderAlpha
open Lean

/-- Raw restricted de Bruijn syntax. Structured global names, level parameter names,
annotations, let nondep flag, projection index and literal payload stay exact. -/
inductive Raw where
  | bvar (i : Nat)
  | sort (u : Level)
  | const (n : Name) (ls : List Level)
  | app (f a : Raw)
  | lam (n : Name) (ty body : Raw) (bi : BinderInfo)
  | pi (n : Name) (ty body : Raw) (bi : BinderInfo)
  | letE (n : Name) (ty val body : Raw) (nd : Bool)
  | proj (n : Name) (i : Nat) (e : Raw)
  | nat (n : Nat)
  | emptyMeta (e : Raw)

/-- Only decorative binder names are standardized. -/
def erase : Raw → Raw
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n ls => .const n ls
  | .app f a => .app (erase f) (erase a)
  | .lam _ a b bi => .lam .anonymous (erase a) (erase b) bi
  | .pi _ a b bi => .pi .anonymous (erase a) (erase b) bi
  | .letE _ a v b nd => .letE .anonymous (erase a) (erase v) (erase b) nd
  | .proj n i e => .proj n i (erase e)
  | .nat n => .nat n
  | .emptyMeta e => .emptyMeta (erase e)

/-- Independent inductive structural alpha relation: only binder display name
is irrelevant. A change in any other constructor payload cannot be hidden. -/
inductive Alpha : Raw → Raw → Prop
  | bvar : Alpha (.bvar i) (.bvar i)
  | sort : Alpha (.sort u) (.sort u)
  | const : Alpha (.const n ls) (.const n ls)
  | app : Alpha a b → Alpha c d → Alpha (.app a c) (.app b d)
  | lam : Alpha a b → Alpha c d → Alpha (.lam n a c bi) (.lam m b d bi)
  | pi : Alpha a b → Alpha c d → Alpha (.pi n a c bi) (.pi m b d bi)
  | letE : Alpha a b → Alpha c d → Alpha e f → Alpha (.letE n a c e nd) (.letE m b d f nd)
  | proj : Alpha a b → Alpha (.proj n i a) (.proj n i b)
  | nat : Alpha (.nat n) (.nat n)
  | emptyMeta : Alpha a b → Alpha (.emptyMeta a) (.emptyMeta b)

theorem erase_idempotent (e : Raw) : erase (erase e)=erase e := by
  induction e <;> simp_all [erase]

theorem alpha_erase (e : Raw) : Alpha e (erase e) := by
  induction e <;> simp only [erase] <;> constructor <;> assumption

theorem alpha_implies_same {a b : Raw} (h : Alpha a b) : erase a=erase b := by
  induction h <;> simp_all [erase]

theorem same_implies_alpha {a b : Raw} (h : erase a=erase b) : Alpha a b := by
  induction a generalizing b <;> cases b <;> simp [erase] at h
  all_goals
    first
    | obtain rfl := h; constructor
    | obtain ⟨rfl,rfl⟩ := h; constructor
    | rcases h with ⟨ea,eb⟩; constructor <;> solve_by_elim
    | rcases h with ⟨ea,eb,rfl⟩; constructor <;> solve_by_elim
    | rcases h with ⟨ea,ev,eb,rfl⟩; constructor <;> solve_by_elim
    | rcases h with ⟨rfl,rfl,ee⟩; constructor; solve_by_elim
    | constructor; solve_by_elim

theorem alpha_iff_same (a b : Raw) : Alpha a b ↔ erase a=erase b :=
  ⟨alpha_implies_same,same_implies_alpha⟩

def looseRange : Raw → Nat
  | .bvar i => i+1
  | .sort _ | .const .. | .nat _ => 0
  | .app f a => max (looseRange f) (looseRange a)
  | .lam _ a b _ | .pi _ a b _ => max (looseRange a) (looseRange b - 1)
  | .letE _ a v b _ => max (max (looseRange a) (looseRange v)) (looseRange b - 1)
  | .proj _ _ e | .emptyMeta e => looseRange e

def dependencies : Raw → List Name
  | .const n _ => [n]
  | .app f a => dependencies f ++ dependencies a
  | .lam _ a b _ | .pi _ a b _ => dependencies a ++ dependencies b
  | .letE _ a v b _ => dependencies a ++ dependencies v ++ dependencies b
  | .proj n _ e => n::dependencies e
  | .emptyMeta e => dependencies e
  | _ => []

def levels : Raw → List Level
  | .sort l => [l]
  | .const _ ls => ls
  | .app f a => levels f ++ levels a
  | .lam _ a b _ | .pi _ a b _ => levels a ++ levels b
  | .letE _ a v b _ => levels a ++ levels v ++ levels b
  | .proj _ _ e | .emptyMeta e => levels e
  | _ => []

theorem alpha_looseRange {a b : Raw} (h : Alpha a b) :
    looseRange a=looseRange b := by
  induction h <;> simp_all [looseRange]

theorem alpha_dependencies {a b : Raw} (h : Alpha a b) :
    dependencies a=dependencies b := by
  induction h <;> simp_all [dependencies]

theorem alpha_levels {a b : Raw} (h : Alpha a b) : levels a=levels b := by
  induction h <;> simp_all [levels]

theorem alpha_closed {a b : Raw} (h : Alpha a b) (depth : Nat) :
    looseRange a ≤ depth ↔ looseRange b ≤ depth := by rw [alpha_looseRange h]

def lift (e : Raw) (cutoff amount : Nat) : Raw :=
  match e with
  | .bvar i => .bvar (if i<cutoff then i else i+amount)
  | .app f a => .app (lift f cutoff amount) (lift a cutoff amount)
  | .lam n a b bi => .lam n (lift a cutoff amount) (lift b (cutoff+1) amount) bi
  | .pi n a b bi => .pi n (lift a cutoff amount) (lift b (cutoff+1) amount) bi
  | .letE n a v b nd => .letE n (lift a cutoff amount) (lift v cutoff amount) (lift b (cutoff+1) amount) nd
  | .proj n i a => .proj n i (lift a cutoff amount)
  | .emptyMeta a => .emptyMeta (lift a cutoff amount)
  | other => other

theorem alpha_lift {a b : Raw} (h : Alpha a b) (c n : Nat) :
    Alpha (lift a c n) (lift b c n) := by
  induction h generalizing c <;> simp only [lift] <;> constructor <;> solve_by_elim

/-- Usual capture-avoiding single de Bruijn substitution, removing the bound slot. -/
def subst (e v : Raw) (depth : Nat) : Raw :=
  match e with
  | .bvar i => if i<depth then .bvar i else if i=depth then lift v 0 depth else .bvar (i-1)
  | .app f a => .app (subst f v depth) (subst a v depth)
  | .lam n a b bi => .lam n (subst a v depth) (subst b v (depth+1)) bi
  | .pi n a b bi => .pi n (subst a v depth) (subst b v (depth+1)) bi
  | .letE n a w b nd => .letE n (subst a v depth) (subst w v depth) (subst b v (depth+1)) nd
  | .proj n i a => .proj n i (subst a v depth)
  | .emptyMeta a => .emptyMeta (subst a v depth)
  | other => other

theorem alpha_subst {a b x y : Raw} (h : Alpha a b) (hv : Alpha x y) (d : Nat) :
    Alpha (subst a x d) (subst b y d) := by
  induction h generalizing d with
  | bvar =>
    simp only [subst]
    split
    · constructor
    · split
      · exact alpha_lift hv 0 d
      · constructor
  | sort => constructor
  | const => constructor
  | app _ _ ih1 ih2 => exact .app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 => exact .lam (ih1 d) (ih2 (d+1))
  | pi _ _ ih1 ih2 => exact .pi (ih1 d) (ih2 (d+1))
  | letE _ _ _ ih1 ih2 ih3 => exact .letE (ih1 d) (ih2 d) (ih3 (d+1))
  | proj _ ih => exact .proj (ih d)
  | nat => constructor
  | emptyMeta _ ih => exact .emptyMeta (ih d)

#print axioms alpha_iff_same
#print axioms alpha_closed
#print axioms alpha_dependencies
#print axioms alpha_levels
#print axioms alpha_lift
#print axioms alpha_subst
end BinderAlpha

