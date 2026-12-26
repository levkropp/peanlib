import Lean4Lean.Theory.VExpr
namespace RustEval
open Lean4Lean
open VExpr
set_option maxHeartbeats 8000000

/-- The independent simultaneous substitution semantics of opening a closure.
Native ordinary inst pushes x on the captured env and evaluates the body.
Logical open-binder readback instead lifts the captured environment and
retains binder 0; the two orders agree universally, not only on closed args. -/
theorem lift_cons_comp (σ : Subst) (x : VExpr) :
    σ.lift.comp (.one x)=σ.cons x := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change (σ i).lift.subst (.one x)=σ i
    rw [lift_subst]
    exact subst_id

theorem closure_push_inst (body x : VExpr) (σ : Subst) :
    (body.subst σ.lift).inst x=body.subst (σ.cons x) := by
  rw [instN_eq,subst_subst]
  change body.subst (σ.lift.comp (.one x))=body.subst (σ.cons x)
  rw [lift_cons_comp]

theorem closure_push_univ (body x : VExpr) (σ : Subst) (us : List VLevel) :
    ((body.instL us).subst σ.lift).inst x=(body.instL us).subst (σ.cons x) :=
  closure_push_inst _ _ _

/-- Concrete de Bruijn environment interpretation: "unread" holes are not
 silently represented by arbitrary available values. A partial evaluation is
 rejected on a variable read of any hole or out-of-range position. -/
abbrev PartialEnv := List (Option VExpr)
def liftEnv : PartialEnv→PartialEnv := List.map (Option.map VExpr.lift)
def under (env : PartialEnv) : PartialEnv := some (.bvar 0)::liftEnv env
def pushEnv (env : PartialEnv) (x : VExpr) : PartialEnv := some x::env
def lookup (env : PartialEnv) (i : Nat) : Option VExpr := (env[i]?).join
def evalReadback (env : PartialEnv) : VExpr→Option VExpr
  | .bvar i => lookup env i
  | .sort u => some (.sort u)
  | .const c us => some (.const c us)
  | .app f a => do return .app (←evalReadback env f) (←evalReadback env a)
  | .lam d b => do return .lam (←evalReadback env d) (←evalReadback (under env) b)
  | .forallE d b => do return .forallE (←evalReadback env d) (←evalReadback (under env) b)

def Agrees (env : PartialEnv) (σ : Subst) : Prop :=
  ∀ i t, lookup env i=some t→σ i=t

theorem under_agrees (env : PartialEnv) (σ : Subst) (h : Agrees env σ) :
    Agrees (under env) σ.lift := by
  intro i t hi
  cases i with
  | zero => simpa [under,liftEnv,lookup,Subst.lift] using hi
  | succ i =>
    simp only [under,lookup,List.getElem?_cons_succ,liftEnv,List.getElem?_map] at hi
    cases he : env[i]? with
    | none => simp [he] at hi
    | some e =>
      rw [he] at hi
      cases e with
      | none => simp at hi
      | some e =>
        simp at hi
        have hr : lookup env i=some e := by simp [lookup,he]
        simp [Subst.lift,h _ _ hr,hi]

theorem push_agrees (env : PartialEnv) (σ : Subst) (x : VExpr) (h : Agrees env σ) :
    Agrees (pushEnv env x) (σ.cons x) := by
  intro i t hi
  cases i with
  | zero => simpa [pushEnv,lookup,Subst.cons] using hi
  | succ i => exact h _ _ hi

/-- Universal partial evaluator readback: for any env satisfying the exact
per-slot relation, every accepted expression denotes simultaneous
substitution. No conversion oracle or unverified variable result. -/
theorem eval_readback_sound (e : VExpr) (env : PartialEnv) (σ : Subst) (out : VExpr)
    (h : Agrees env σ) (he : evalReadback env e=some out) :
    e.subst σ=out := by
  induction e generalizing env σ out with
  | bvar i => exact h _ _ he
  | sort u => cases he; rfl
  | const c us => cases he; rfl
  | app f a hf ha =>
    simp [evalReadback,Option.bind_eq_some_iff] at he
    obtain ⟨fv,ef,av,ea,ho⟩ := he
    subst out
    simp [VExpr.subst,hf _ _ _ h ef,ha _ _ _ h ea]
  | lam d b hd hb =>
    simp [evalReadback,Option.bind_eq_some_iff] at he
    obtain ⟨dv,ed,bv,eb,ho⟩ := he
    subst out
    simp [VExpr.subst,hd _ _ _ h ed,hb _ _ _ (under_agrees _ _ h) eb]
  | forallE d b hd hb =>
    simp [evalReadback,Option.bind_eq_some_iff] at he
    obtain ⟨dv,ed,bv,eb,ho⟩ := he
    subst out
    simp [VExpr.subst,hd _ _ _ h ed,hb _ _ _ (under_agrees _ _ h) eb]

theorem exact_partial_inst (e x : VExpr) (env : PartialEnv) (σ : Subst)
    (underOut pushedOut : VExpr) (h : Agrees env σ)
    (hu : evalReadback (under env) e=some underOut)
    (hp : evalReadback (pushEnv env x) e=some pushedOut) :
    underOut.inst x=pushedOut := by
  have a := eval_readback_sound _ _ _ _ (under_agrees _ _ h) hu
  have b := eval_readback_sound _ _ _ _ (push_agrees _ _ _ h) hp
  rw [←a,closure_push_inst,b]
#print axioms lift_cons_comp
#print axioms closure_push_inst
#print axioms closure_push_univ
#print axioms under_agrees
#print axioms push_agrees
#print axioms eval_readback_sound
#print axioms exact_partial_inst
end RustEval
