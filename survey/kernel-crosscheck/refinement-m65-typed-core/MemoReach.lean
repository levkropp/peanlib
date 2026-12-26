import EvalMemo
namespace RustEval
open Lean4Lean
set_option maxHeartbeats 8000000
/-- No assumed correctness of logical cache contents: every reachable cache
is constructed from empty, accepted source-model steps or exact reset. -/
inductive EvalReach : EvalDb→EvalCache→Prop where
  | empty (db : EvalDb) : EvalReach db EvalCache.empty
  | step {db : EvalDb} {before after : EvalCache} {k : EvalKey} {out : VExpr} :
      EvalReach db before→evalStep db before k=some (out,after)→EvalReach db after
  | reset {db other : EvalDb} {before : EvalCache} :
      EvalReach db before→EvalReach other (evalClear before)

theorem reachable_memo_valid (db : EvalDb) (c : EvalCache) (h : EvalReach db c) : MemoValid db c := by
  induction h with
  | empty => exact eval_empty_valid _
  | step _ hstep ih => exact (eval_step_sound _ _ _ _ _ ih hstep).2
  | reset _ ih => exact eval_clear_reuse _ _ _ ih

theorem reachable_eval_sound (db : EvalDb) (c next : EvalCache) (k : EvalKey) (out : VExpr)
    (h : EvalReach db c) (accept : evalStep db c k=some (out,next)) :
    evalExpected db k=some out ∧ EvalReach db next :=
  ⟨(eval_step_sound _ _ _ _ _ (reachable_memo_valid _ _ h) accept).1,.step h accept⟩

/-- Authenticated semantic source term and exact database readback become
independent simultaneous substitution whenever logical cache accepts. -/
theorem reachable_eval_independent (db : EvalDb) (c next : EvalCache) (k : EvalKey)
    (out e : VExpr) (raw : RustTypedReadback.RawExpr) (ps : List Nat) (us : List VLevel)
    (env : PartialEnv) (σ : VExpr.Subst)
    (hd : db.expr k.expr=some (raw,ps)) (ht : RustTypedReadback.toVExpr ps raw=some e)
    (hs : db.sub k.sub=some us) (he : envFor db k.env=some env) (agree : Agrees env σ)
    (reach : EvalReach db c) (accept : evalStep db c k=some (out,next)) :
    (e.instL us).subst σ=out := by
  have h := (reachable_eval_sound _ _ _ _ _ reach accept).1
  simp [evalExpected,hd,ht,hs,he] at h
  exact eval_readback_sound _ _ _ _ agree h

#print axioms reachable_memo_valid
#print axioms reachable_eval_sound
#print axioms reachable_eval_independent
end RustEval
