import ProofIrrel
import Binders
import Lean4Lean.Theory.Typing.Lemmas
namespace RustCore
open Lean4Lean RustApp
set_option maxHeartbeats 8000000

/-- Source def_eq_binding_open shares the right domain's fresh local.
Transport the independent body equality from right-domain context to left,
then use declarative Lambda/Pi congruence. Ordered axiom-free environment is
independently validated (not arbitrary environment axioms). -/
theorem lambda_right_binder (env : VEnv) (U : Nat) (Γ : List VExpr) (A A' b b' B : VExpr)
    (u : VLevel) (ordered : env.Ordered) (domain : env.IsDefEq U Γ A A' (.sort u))
    (body : env.IsDefEq U (A'::Γ) b b' B) :
    env.IsDefEq U Γ (.lam A b) (.lam A' b') (.forallE A B) :=
  .lamDF domain (domain.symm.defeqDF_l ordered body)

theorem pi_right_binder (env : VEnv) (U : Nat) (Γ : List VExpr) (A A' b b' : VExpr)
    (u v : VLevel) (ordered : env.Ordered) (domain : env.IsDefEq U Γ A A' (.sort u))
    (body : env.IsDefEq U (A'::Γ) b b' (.sort v)) :
    env.IsDefEq U Γ (.forallE A b) (.forallE A' b') (.sort (.imax u v)) :=
  .forallEDF domain (domain.symm.defeqDF_l ordered body)

/-- Both source arguments and body contexts remain well typed under every
previous conversion. Compare head first, then arguments in order; each
argument's actual dependent domain is encoded by the type-indexed step. -/
inductive EqAppWalk (env : VEnv) (U : Nat) (Γ : List VExpr) :
    VExpr→VExpr→VExpr→List VExpr→List VExpr→VExpr→Prop where
  | nil (f g ty) : EqAppWalk env U Γ f g ty [] [] ty
  | cons {f g A B a b out as bs} :
      env.IsDefEq U Γ a b A →
      EqAppWalk env U Γ (.app f a) (.app g b) (B.inst a) as bs out →
      EqAppWalk env U Γ f g (.forallE A B) (a::as) (b::bs) out

theorem eq_app_walk_lengths (env : VEnv) (U : Nat) (Γ : List VExpr)
    (f g ty : VExpr) (as bs : List VExpr) (out : VExpr)
    (walk : EqAppWalk env U Γ f g ty as bs out) : as.length=bs.length := by
  induction walk with
  | nil=>rfl
  | cons _ _ ih=>simp [ih]

theorem eq_app_walk_sound (env : VEnv) (U : Nat) (Γ : List VExpr)
    (f g ty : VExpr) (as bs : List VExpr) (out : VExpr)
    (heads : env.IsDefEq U Γ f g ty) (walk : EqAppWalk env U Γ f g ty as bs out) :
    env.IsDefEq U Γ (apps f as) (apps g bs) out := by
  induction walk with
  | nil=>exact heads
  | cons arg rest ih=>exact ih (.appDF heads arg)

/-- Source eta opens a fresh x, closes it, reads the canonical expansion
lambda with the inferred domain, then compares t with that expansion.
Given exact expanded readback, independent declarative eta suffices. -/
theorem eta_source_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (t s A B : VExpr)
    (typed : env.HasType U Γ s (.forallE A B))
    (expansion : env.IsDefEq U Γ t (.lam A (.app s.lift (.bvar 0))) (.forallE A B)) :
    env.IsDefEq U Γ t s (.forallE A B) :=
  .trans expansion (.eta typed)

/-- Cheap beta / ordinary closure inst: actual body readback (proved M61)
and exact independently typed inputs justify reduction through the kernel
declarative beta constructor. -/
theorem beta_source_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A B b a out : VExpr)
    (hb : env.HasType U (A::Γ) b B) (ha : env.HasType U Γ a A)
    (readback : out=b.inst a) :
    env.IsDefEq U Γ (.app (.lam A b) a) out (B.inst a) := by
  rw [readback]
  exact .beta hb ha

#print axioms lambda_right_binder
#print axioms pi_right_binder
#print axioms eq_app_walk_lengths
#print axioms eq_app_walk_sound
#print axioms eta_source_sound
#print axioms beta_source_sound
end RustCore
