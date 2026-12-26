import QuotTypes
import QuotSource
import IotaTypedSchema
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

inductive QKind where | type | ctor | lift | ind
deriving DecidableEq

def reducePlan (k : QKind) : Option (Nat×Nat) :=
  match k with | .lift=>some (5,3) | .ind=>some (4,3) | _=>none

/-- Native primitive reduction after checked quotient major WHNF. Exact
constructor kind/name authority comes from the authenticated primitive
package; unsupported major normalization is outside this function. -/
def sourceQuotReduce (k : QKind) (args : List VExpr) : Option VExpr :=
  if parseApp ExactQuot.reduceQuotRust QuotGrammar.reduceQuotRust then
    (reducePlan k).bind fun (majorIdx,argIdx) =>
    args[majorIdx]?.bind fun major =>
    args[argIdx]?.bind fun f =>
    match (rawSpine major).1,(rawSpine major).2.reverse with
    | .const `Quot.mk _,[_,_,a] => some (apps f (a::args.drop (majorIdx+1)))
    | _,_=>none
  else none

theorem source_quot_plan_sound (k : QKind) (args : List VExpr) (out : VExpr)
    (h : sourceQuotReduce k args=some out) :
    ∃ majorIdx argIdx major f ls alpha rel a,
      reducePlan k=some (majorIdx,argIdx) ∧ args[majorIdx]?=some major ∧
      args[argIdx]?=some f ∧ major=apps (.const `Quot.mk ls) [alpha,rel,a] ∧
      out=apps f (a::args.drop (majorIdx+1)) := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte,Option.bind_eq_some_iff] at h
  obtain ⟨⟨m,i⟩,hm,maj,hmaj,f,hf,hr⟩ := h
  have he := raw_spine_exact maj
  cases hh : (rawSpine maj).1 <;> simp [hh] at hr
  case const n ls =>
    by_cases hn : n=`Quot.mk
    · subst n
      cases ha : (rawSpine maj).2.reverse with
      | nil => simp [ha] at hr
      | cons alpha tail =>
        cases tail with
        | nil => simp [ha] at hr
        | cons rel tail =>
          cases tail with
          | nil => simp [ha] at hr
          | cons a tail =>
            cases tail with
            | nil =>
              simp [ha] at hr
              rw [hh,ha] at he
              exact ⟨m,i,maj,f,ls,alpha,rel,a,hm,hmaj,hf,he.symm,hr.symm⟩
            | cons a as => simp [ha] at hr
    · simp [hn] at hr

theorem checked_quot_schema (env : VEnv) (df : VDefEq) (h : checkedQuot=some env)
    (hf : df∈[liftSchema,indSchema]) : env.defeqs df := by
  change ((checkedSignatures VEnv.empty quotSignatures).bind fun e=>checkedRules e [liftSchema,indSchema])=some env at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨mid,hm,hr⟩ := h
  exact (checked_rules_members _ _ _ _ hr).mpr (Or.inl hf)

theorem checked_quot_schema_open (env : VEnv) (df : VDefEq) (hc : checkedQuot=some env)
    (hf : df∈[liftSchema,indSchema]) (U : Nat) (Γ : List VExpr) (ls : List VLevel)
    (as : List VExpr) (A pre post : VExpr) (hls : ∀ l∈ls,l.WF U) (hlen : ls.length=df.uvars)
    (hwalk : structuralWalk env U Γ (df.type.instL ls) as=some A)
    (stepsL stepsR : Nat)
    (hl : betaMany env U Γ A stepsL (apps (df.lhs.instL ls) as)=some pre)
    (hr : betaMany env U Γ A stepsR (apps (df.rhs.instL ls) as)=some post) :
    env.IsDefEq U Γ pre post A := by
  have eq : env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
    .extra (checked_quot_schema _ _ hc hf) hls hlen
  exact .trans (.symm (beta_many_sound _ _ _ _ _ _ _ hl))
    (.trans (eq_app_walk_sound _ _ _ _ _ _ _ _ _ eq
      (same_args_eq_walk _ _ _ _ _ _ _ _ hwalk))
      (beta_many_sound _ _ _ _ _ _ _ hr))

#print axioms source_quot_plan_sound
#print axioms checked_quot_schema
#print axioms checked_quot_schema_open
end RustQuot
