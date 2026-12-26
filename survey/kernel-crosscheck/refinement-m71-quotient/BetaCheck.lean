import IotaBeta
import TypedCongruence
namespace RustIota
open Lean4Lean RustApp RustCore RustEval RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Independent structural application walk lifts a typed equality through
the same sequence of dependent arguments; every argument is independently
checked against the exact prior domain. -/
theorem same_args_eq_walk (env : VEnv) (U : Nat) (Γ : List VExpr)
    (f g ty : VExpr) (as : List VExpr) (out : VExpr)
    (h : structuralWalk env U Γ ty as=some out) :
    EqAppWalk env U Γ f g ty as as out := by
  induction as generalizing f g ty with
  | nil =>
    simp [structuralWalk] at h
    subst out
    exact .nil _ _ _
  | cons a as ih =>
    cases ty <;> simp [structuralWalk,Option.bind_eq_some_iff] at h
    case forallE A B =>
      obtain ⟨argty,ha,he,hr⟩ := h
      exact .cons (he ▸ infer_sound ha) (ih _ _ _ hr)

def betaHeadCheck (env : VEnv) (U : Nat) (Γ : List VExpr) (A body a : VExpr)
    (rest : List VExpr) : Option (VExpr × VExpr) := do
  let .sort _ ← infer env U Γ A | none
  let B ← infer env U (A::Γ) body
  let ta ← infer env U Γ a
  if ta≠A then none else
  let out ← structuralWalk env U Γ (B.inst a) rest
  some (apps (body.inst a) rest,out)

theorem beta_head_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A body a : VExpr)
    (rest : List VExpr) (out ty : VExpr)
    (h : betaHeadCheck env U Γ A body a rest=some (out,ty)) :
    env.IsDefEq U Γ (apps (.lam A body) (a::rest)) out ty := by
  unfold betaHeadCheck at h
  cases hd : infer env U Γ A with
  | none => simp [hd] at h
  | some d =>
    cases d <;> simp [hd,Option.bind_eq_some_iff] at h
    case sort dl =>
      obtain ⟨B,hB,ta,ha,he,ht⟩ := h
      obtain ⟨hwalk, hout⟩ := ht
      subst out
      have b : env.IsDefEq U Γ (.app (.lam A body) a) (body.inst a) (B.inst a) :=
        .beta (infer_sound hB) (he ▸ infer_sound ha)
      change env.IsDefEq U Γ (apps (.app (.lam A body) a) rest) (apps (body.inst a) rest) ty
      exact eq_app_walk_sound _ _ _ _ _ _ _ _ _ b (same_args_eq_walk _ _ _ _ _ _ _ _ hwalk)

def betaOnce (env : VEnv) (U : Nat) (Γ : List VExpr) (e : VExpr) : Option (VExpr × VExpr) :=
  if parseApp ExactCore.betaRust CoreGrammar.betaRust then
    match (rawSpine e).1,(rawSpine e).2.reverse with
    | .lam A b,a::rest=>betaHeadCheck env U Γ A b a rest
    | _,_=>none
  else none

theorem beta_once_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (e out ty : VExpr)
    (h : betaOnce env U Γ e=some (out,ty)) : env.IsDefEq U Γ e out ty := by
  simp only [betaOnce,source_beta,↓reduceIte] at h
  have hr := raw_spine_exact e
  cases hs : rawSpine e with
  | mk f revArgs =>
    rw [hs] at h hr
    simp only at h hr
    cases f <;> cases ha : revArgs.reverse <;> rw [ha] at h hr <;> try (cases h)
    case lam.cons d b a as =>
      rw [←hr]
      exact beta_head_sound _ _ _ _ _ _ _ _ _ h

def betaMany (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) : Nat→VExpr→Option VExpr
  | 0,e=>if infer env U Γ e=some A then some e else none
  | n+1,e=>do
    let (e',ty) ← betaOnce env U Γ e
    if ty=A then betaMany env U Γ A n e' else none

theorem beta_many_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr) (n : Nat)
    (h : betaMany env U Γ A n e=some out) : env.IsDefEq U Γ e out A := by
  induction n generalizing e with
  | zero =>
    unfold betaMany at h
    split at h
    · rename_i he
      cases h
      exact infer_sound he
    · cases h
  | succ n ih =>
    change ((betaOnce env U Γ e).bind fun (e',ty)=>if ty=A then betaMany env U Γ A n e' else none)=some out at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨e',ty⟩,he,hr⟩ := h
    by_cases ht : ty=A
    · simp only [ht,↓reduceIte] at hr
      exact .trans (ht ▸ beta_once_sound _ _ _ _ _ _ he) (ih _ hr)
    · simp [ht] at hr

#print axioms same_args_eq_walk
#print axioms beta_head_sound
#print axioms beta_once_sound
#print axioms beta_many_sound
end RustIota
