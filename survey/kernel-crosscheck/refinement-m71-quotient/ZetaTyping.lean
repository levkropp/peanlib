import ZetaSource
import BoundTyped
import BetaCheck
import ClosureSubst
namespace RustZeta
open Lean4Lean RustApp RustCore RustEval RustIota RustTypedReadback RustCheck RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Let elaborated as its exact typed lambda application. This independent
model has no primitive let constructor. Unsupported raw projection/literal
and metadata forms remain rejected, not silently dropped. -/
def toLetVExpr (ps : List Nat) : RawExpr→Option VExpr
  | .bvar i=>some (.bvar i)
  | .sort l=>do pure (.sort (←translate ps l))
  | .constant path ls=>do pure (.const (←decodeName path) (←ls.mapM (translate ps)))
  | .app f a=>do pure (.app (←toLetVExpr ps f) (←toLetVExpr ps a))
  | .lam _ t b _=>do pure (.lam (←toLetVExpr ps t) (←toLetVExpr ps b))
  | .pi _ t b _=>do pure (.forallE (←toLetVExpr ps t) (←toLetVExpr ps b))
  | .letE _ t v b _=>do pure (.app (.lam (←toLetVExpr ps t) (←toLetVExpr ps b)) (←toLetVExpr ps v))
  | _=>none

theorem translation_extends (ps : List Nat) (r : RawExpr) (e : VExpr)
    (h : toVExpr ps r=some e) : toLetVExpr ps r=some e := by
  induction r generalizing e <;> simp [toVExpr,toLetVExpr,Option.bind_eq_some_iff] at h ⊢ <;> try assumption
  case app f a ihf iha =>
    obtain ⟨f',hf,a',ha,he⟩ := h
    exact ⟨f',ihf _ hf,a',iha _ ha,he⟩
  case lam n d b bi ihd ihb =>
    obtain ⟨d',hd,b',hb,he⟩ := h
    exact ⟨d',ihd _ hd,b',ihb _ hb,he⟩
  case pi n d b bi ihd ihb =>
    obtain ⟨d',hd,b',hb,he⟩ := h
    exact ⟨d',ihd _ hd,b',ihb _ hb,he⟩

def sourceZetaRaw (env : PartialEnv) (value body : VExpr) : Option VExpr :=
  if parseApp ExactZeta.zetaRust ZetaGrammar.zetaRust then
    (evalReadback env value).bind fun x=>evalReadback (pushEnv env x) body
  else none

theorem source_zeta_readback (env : PartialEnv) (σ : VExpr.Subst) (value body out : VExpr)
    (he : Agrees env σ) (h : sourceZetaRaw env value body=some out) :
    (body.subst σ.lift).inst (value.subst σ)=out := by
  simp only [sourceZetaRaw,source_zeta,↓reduceIte,Option.bind_eq_some_iff] at h
  obtain ⟨v,hv,hb⟩ := h
  have hv' := eval_readback_sound _ _ _ _ he hv
  have hb' := eval_readback_sound _ _ _ _ (push_agrees _ _ _ he) hb
  rw [closure_push_inst,hv']
  exact hb'

/-- Source let checking's strict exact-type branch, modeled as a typed lambda
application check. Unlike native, no conversion fallback is admitted. -/
def sourceLetCheck (env : VEnv) (U : Nat) (Γ : List VExpr) (ty value body : VExpr) :
    Option (VExpr × VExpr) :=
  if parseApp ExactZeta.letTypeRust ZetaGrammar.letTypeRust &&
     parseApp ExactZeta.zetaRust ZetaGrammar.zetaRust then
    betaHeadCheck env U Γ ty body value []
  else none

theorem source_let_check_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (ty value body out A : VExpr)
    (h : sourceLetCheck env U Γ ty value body=some (out,A)) :
    env.IsDefEq U Γ (.app (.lam ty body) value) out A := by
  simp only [sourceLetCheck,source_let_type,source_zeta,Bool.and_self,↓reduceIte] at h
  exact beta_head_sound env U Γ ty body value [] out A h

theorem source_let_eval_check (env : VEnv) (U : Nat) (Γ : List VExpr)
    (envPart : PartialEnv) (σ : VExpr.Subst) (ty value body out A : VExpr)
    (agree : Agrees envPart σ)
    (evalOk : sourceZetaRaw envPart value body=some out)
    (h : sourceLetCheck env U Γ (ty.subst σ) (value.subst σ) (body.subst σ.lift)=some (out,A)) :
    env.IsDefEq U Γ (.app (.lam (ty.subst σ) (body.subst σ.lift)) (value.subst σ)) out A ∧
    (body.subst σ.lift).inst (value.subst σ)=out :=
  ⟨source_let_check_sound _ _ _ _ _ _ _ _ h,source_zeta_readback _ _ _ _ _ agree evalOk⟩

#print axioms translation_extends
#print axioms source_zeta_readback
#print axioms source_let_check_sound
#print axioms source_let_eval_check
end RustZeta
