import TypedCongruence
import ClosureSubst
namespace RustCore
open Lean4Lean RustApp RustEval
set_option maxHeartbeats 8000000

/-- Native beta peels exactly the raw leading Lam chain before evaluating its
body once. It does not keep peeling a newly substituted lambda in the same
call; leftover args are reassembled, and whnf may take a later step. -/
def peelCount : VExpr→List VExpr→Nat
  | .lam _ body,_::as=>peelCount body as+1
  | _,_=>0

def bulkReadback (e : VExpr) (σ : VExpr.Subst) : List VExpr→VExpr
  | []=>e.subst σ
  | a::as=>match e with
    | .lam _ b=>bulkReadback b (σ.cons a) as
    | _=>apps (e.subst σ) (a::as)

def stepCount : Nat→VExpr→List VExpr→Option VExpr
  | 0,e,as=>some (apps e as)
  | n+1,.lam _ b,a::as=>stepCount n (b.inst a) as
  | _,_,_=>none

/-- Native bulk push/eval and exact count of ordinary binder substitutions
are semantically identical for arbitrary captured substitutions and args.
The raw syntax stop criterion is retained, even if substitution creates a
new head Lam. -/
theorem bulk_beta_exact (e : VExpr) (σ : VExpr.Subst) (as : List VExpr) :
    stepCount (peelCount e as) (e.subst σ) as=some (bulkReadback e σ as) := by
  induction as generalizing e σ with
  | nil => cases e <;> rfl
  | cons a as ih =>
    cases e <;> simp only [peelCount,bulkReadback,stepCount]
    case lam t b =>
      change stepCount (peelCount b as) ((b.subst σ.lift).inst a) as=some (bulkReadback b (σ.cons a) as)
      rw [closure_push_inst]
      exact ih _ _

def sourceBulkBeta (e : VExpr) (σ : VExpr.Subst) (as : List VExpr) : Option VExpr :=
  if parseApp ExactCore.betaRust CoreGrammar.betaRust then some (bulkReadback e σ as) else none

theorem source_bulk_beta_exact (e : VExpr) (σ : VExpr.Subst) (as : List VExpr) :
    sourceBulkBeta e σ as=stepCount (peelCount e as) (e.subst σ) as := by
  simp [sourceBulkBeta,source_beta,bulk_beta_exact]

/-- Path of independent typed reductions at one common type, as source
WHNF and lazy delta update a current value. Each transition is proof-
carrying; a native reduction return by itself is not evidence. -/
inductive EqChain (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) : VExpr→VExpr→Prop where
  | refl {e} : env.HasType U Γ e A→EqChain env U Γ A e e
  | next {e f g} : env.IsDefEq U Γ e f A→EqChain env U Γ A f g→EqChain env U Γ A e g

theorem chain_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (h : EqChain env U Γ A e f) : env.IsDefEq U Γ e f A := by
  induction h with
  | refl ht=>exact ht
  | next he _ ih=>exact .trans he ih

/-- Two actual source normalization paths and a typed final comparison
transport the independent judgment back to original source terms. -/
theorem reduced_comparison_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s t' s' : VExpr)
    (left : EqChain env U Γ A t t') (right : EqChain env U Γ A s s')
    (last : env.IsDefEq U Γ t' s' A) : env.IsDefEq U Γ t s A :=
  .trans (chain_typed _ _ _ _ _ _ left) (.trans last (.symm (chain_typed _ _ _ _ _ _ right)))

#print axioms bulk_beta_exact
#print axioms source_bulk_beta_exact
#print axioms chain_typed
#print axioms reduced_comparison_typed
end RustCore
