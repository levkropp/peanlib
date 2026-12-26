import EvalSource
import ClosureSubst
import Application
namespace RustEval
open Lean4Lean RustApp
set_option maxHeartbeats 8000000

/-- Native walks outward from the most recent application and collects
arguments reverse order. Both fixed and wide branches evaluate in the
opposite/chronological order, then mk_apps. -/
def rawSpine : VExpr→VExpr × List VExpr
  | .app f a => let (head,args):=rawSpine f; (head,a::args)
  | e => (e,[])

theorem raw_spine_exact (e : VExpr) :
    apps (rawSpine e).1 (rawSpine e).2.reverse=e := by
  induction e with
  | app f a ih =>
    simp [rawSpine,List.reverse_cons,apps_append,ih,apps]
  | bvar | sort | const | lam | forallE => rfl

def evalSpine (env : PartialEnv) (head : VExpr) (args : List VExpr) : Option VExpr := do
  let h ← evalReadback env head
  let as ← args.mapM (evalReadback env)
  pure (apps h as)

theorem eval_spine_exact (env : PartialEnv) (head : VExpr) (args : List VExpr) :
    evalSpine env head args=evalReadback env (apps head args) := by
  induction args generalizing head with
  | nil => simp [evalSpine,apps]
  | cons a as ih =>
    rw [show apps head (a::as)=apps (.app head a) as from rfl,←ih]
    simp [evalSpine,evalReadback,List.mapM_cons]
    cases h : evalReadback env head <;> cases a' : evalReadback env a <;> simp [h,a']
    cases List.mapM (evalReadback env) as <;> rfl

def sourceAppEval (env : PartialEnv) (e : VExpr) : Option VExpr :=
  if parseApp ExactEval.missRust EvalGrammar.missRust && parseApp ExactEval.wideRust EvalGrammar.wideRust then
    let (head,reverseArgs) := rawSpine e
    evalSpine env head reverseArgs.reverse
  else none

/-- Fixed-width/wide path share the same exact independent semantics. No
32- or 64-bit array/index overflow or heap allocation claim from this theorem. -/
theorem source_app_eval_exact (env : PartialEnv) (e : VExpr) :
    sourceAppEval env e=evalReadback env e := by
  simp [sourceAppEval,source_eval_miss,source_eval_wide,eval_spine_exact,raw_spine_exact]

theorem source_app_eval_sound (env : PartialEnv) (σ : VExpr.Subst) (e out : VExpr)
    (h : Agrees env σ) (accept : sourceAppEval env e=some out) : e.subst σ=out := by
  rw [source_app_eval_exact] at accept
  exact eval_readback_sound _ _ _ _ h accept

#print axioms raw_spine_exact
#print axioms eval_spine_exact
#print axioms source_app_eval_exact
#print axioms source_app_eval_sound
end RustEval
