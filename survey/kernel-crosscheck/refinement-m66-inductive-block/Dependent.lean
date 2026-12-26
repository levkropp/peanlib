import Lean4Lean.Theory.Typing.Basic
import Lean4Lean.Theory.LevelDecide
namespace RestrictedDependent
open Lean4Lean
deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr

/-- A de Bruijn local lookup returns a type lifted past the binder at each step,
as prescribed by Lean4Lean.Lookup. -/
def lookupTy : List VExpr → Nat → Option VExpr
  | [], _ => none
  | a::_, 0 => some a.lift
  | _::g, i+1 => (lookupTy g i).map VExpr.lift

theorem lookupTy_sound (h : lookupTy g i = some a) : Lookup g i a := by
  induction g generalizing i a with
  | nil => simp [lookupTy] at h
  | cons b g ih =>
    cases i with
    | zero => simp [lookupTy] at h; subst a; exact .zero
    | succ i =>
      cases hi : lookupTy g i with
      | none => simp [lookupTy,hi] at h
      | some t =>
        simp [lookupTy,hi] at h
        subst a
        exact .succ (ih hi)

def levelsWF (u : Nat) (ls : List VLevel) : Bool := ls.all fun l => decide (l.WF u)
theorem levelsWF_sound (h : levelsWF u ls = true) : ∀ l ∈ ls, l.WF u := by
  simpa [levelsWF,List.all_eq_true] using h

theorem levelsReflexive (ls : List VLevel) : List.Forall₂ (fun x y => x ≈ y) ls ls := by
  induction ls with
  | nil => exact .nil
  | cons a rest ih => exact .cons rfl ih

/-- Executable restricted dependent checker over the upstream independent
Lean4Lean declarative model. Exact structural equality only; no delta/beta conversion,
no inductive computation and no projection/literal/let constructors in VExpr. -/
def infer (env : VEnv) (u : Nat) (g : List VExpr) : VExpr → Option VExpr
  | .bvar i => lookupTy g i
  | .sort l => if l.WF u then some (.sort (.succ l)) else none
  | .const c ls => do
    let ci ← env.constants c
    if ls.length == ci.uvars && levelsWF u ls then some (ci.type.instL ls) else none
  | .app f a => do
    let .forallE A B ← infer env u g f | none
    let t ← infer env u g a
    if t = A then some (B.inst a) else none
  | .lam A body => do
    let .sort _ ← infer env u g A | none
    let B ← infer env u (A::g) body
    some (.forallE A B)
  | .forallE A B => do
    let .sort l ← infer env u g A | none
    let .sort m ← infer env u (A::g) B | none
    some (.sort (.imax l m))

theorem infer_sound (h : infer env u g e = some t) : env.HasType u g e t := by
  induction e generalizing g t with
  | bvar i => exact .bvar (lookupTy_sound h)
  | sort l =>
    by_cases hl : l.WF u
    · simp [infer,hl] at h
      subst t
      exact .sortDF hl hl rfl
    · simp [infer,hl] at h
  | const c ls =>
    cases hc : env.constants c with
    | none => simp [infer,hc] at h
    | some ci =>
      by_cases hlen : ls.length = ci.uvars
      · by_cases hlevels : levelsWF u ls = true
        · simp [infer,hc,hlen,hlevels] at h
          subst t
          exact .constDF hc (levelsWF_sound hlevels) (levelsWF_sound hlevels) hlen (levelsReflexive ls)
        · simp [infer,hc,hlen,hlevels] at h
      · simp [infer,hc,hlen] at h
  | app f a ihf iha =>
    cases hf : infer env u g f with
    | none => simp [infer,hf] at h
    | some ft =>
      cases ft <;> simp [infer,hf] at h
      case forallE A B =>
        cases ha : infer env u g a with
        | none => simp [ha] at h
        | some atype =>
          by_cases he : atype = A
          · simp [ha,he] at h
            subst t
            exact .appDF (ihf hf) (he ▸ iha ha)
          · simp [ha,he] at h
  | lam A body ihA ihb =>
    cases ha : infer env u g A with
    | none => simp [infer,ha] at h
    | some atype =>
      cases atype <;> simp [infer,ha] at h
      case sort l =>
        cases hb : infer env u (A::g) body with
        | none => simp [hb] at h
        | some B =>
          simp [hb] at h
          subst t
          exact .lamDF (ihA ha) (ihb hb)
  | forallE A B ihA ihB =>
    cases ha : infer env u g A with
    | none => simp [infer,ha] at h
    | some atype =>
      cases atype <;> simp [infer,ha] at h
      case sort l =>
        cases hb : infer env u (A::g) B with
        | none => simp [hb] at h
        | some btype =>
          cases btype <;> simp [hb] at h
          case sort m =>
            subst t
            exact .forallEDF (ihA ha) (ihB hb)

/-- Explicit ordinary universe parameter instantiation is already handled by
the upstream semantic type in constDF. No syntactic specialization is assumed. -/
theorem constant_type_sound {env : VEnv} (hc : env.constants c = some ci)
    (hl : ls.length = ci.uvars) (hw : levelsWF u ls = true) :
    env.HasType u g (.const c ls) (ci.type.instL ls) :=
  .constDF hc (levelsWF_sound hw) (levelsWF_sound hw) hl (levelsReflexive ls)

/-- Exact Prop guard for arbitrary universe parameter valuations, using upstream's
machine-checked complete level equivalence decision procedure. -/
def checkTheorem (env : VEnv) (u : Nat) (expected value : VExpr) : Bool :=
  match infer env u [] expected with
  | some (.sort l) =>
    decide (l.WF u) && decide (l ≈ .zero) && decide (infer env u [] value = some expected)
  | _ => false

theorem checkTheorem_sound {env : VEnv} (h : checkTheorem env u expected value = true) :
    env.HasType u [] expected (.sort .zero) ∧ env.HasType u [] value expected := by
  unfold checkTheorem at h
  cases ht : infer env u [] expected with
  | none => simp [ht] at h
  | some v =>
    cases v <;> simp [ht] at h
    case sort l =>
      obtain ⟨⟨hw,he⟩,hv⟩ := h
      have ht' : env.HasType u [] expected (.sort l) := infer_sound ht
      have hsort : env.IsDefEq u [] (.sort l) (.sort .zero) (.sort (.succ l)) :=
        .sortDF hw trivial he
      exact ⟨.defeqDF hsort ht',infer_sound hv⟩

/-- Closed, genuinely dependent identity theorem: forall P : Prop, P -> P. -/
def idType : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def idProof : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
example : checkTheorem VEnv.empty 0 idType idProof = true := by decide
theorem id_checked : VEnv.empty.HasType 0 [] idType (.sort .zero) ∧
    VEnv.empty.HasType 0 [] idProof idType := checkTheorem_sound (by decide)

-- Universe-polymorphic dependent identity, checked with one arbitrary parameter.
def uidType : VExpr := .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))
def uidProof : VExpr := .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))
example : infer VEnv.empty 1 [] uidProof = some uidType := by decide
theorem universe_id_checked : VEnv.empty.HasType 1 [] uidProof uidType := infer_sound (by decide)

/-- Actual dependent application substitution: specializing id at Prop (type
Sort 1, with universe parameter 1 in the identity) substitutes Prop in the
body; no manual nondependent approximation. -/
def specialized : VExpr :=
  .app (uidProof.instL [.succ .zero]) (.sort .zero)
def specializedTy : VExpr := .forallE (.sort .zero) (.sort .zero)
example : infer VEnv.empty 0 [] specialized = some specializedTy := by decide
theorem dependent_application_checked : VEnv.empty.HasType 0 [] specialized specializedTy :=
  infer_sound (by decide)

#print axioms checkTheorem_sound
#print axioms id_checked
#print axioms universe_id_checked
#print axioms dependent_application_checked
#print axioms Lean4Lean.VLevel.leB_iff
#print axioms lookupTy_sound
#print axioms levelsWF_sound
#print axioms levelsReflexive
#print axioms infer_sound
#print axioms constant_type_sound
end RestrictedDependent