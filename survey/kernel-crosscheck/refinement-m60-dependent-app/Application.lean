import Unread
namespace RustApp
open RustInst RustCheck RustTypedReadback Lean4Lean RestrictedDependent
set_option maxHeartbeats 8000000

/-- Exact identity branch or independently justified typed conversion.
Native IDs/ensure_pi fresh values need the exact semantic readback relation.
Eager and normal conversion modes use the same typed correctness condition. -/
inductive TypeView (env : VEnv) (U : Nat) (Γ : List VExpr) (old new : VExpr) : Prop where
  | identity : old=new→TypeView env U Γ old new
  | converted (level : VLevel) :
      env.IsDefEq U Γ old new (.sort level)→TypeView env U Γ old new

theorem view_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (e old new : VExpr)
    (v : TypeView env U Γ old new) (h : env.HasType U Γ e old) :
    env.HasType U Γ e new := by
  cases v with
  | identity he => exact he ▸ h
  | converted l he => exact .defeqDF he h

/-- Ordinary/PiTyped/shown result readback, with source's unread fast branch
proved independent of the argument. Any nonidentical semantic type returned
by the evaluator needs independently typed conversion evidence. -/
inductive ResultView (env : VEnv) (U : Nat) (Γ : List VExpr) (body arg out : VExpr) : Prop where
  | direct : out=body.inst arg→ResultView env U Γ body arg out
  | unreadFast (ps : List Nat) (raw : RawExpr) (placeholder : VExpr)
      (hr : toVExpr ps raw=some body)
      (hMask : SleanMetadata.quickBinder (eraseMetadata raw)=some false)
      (hOut : out=body.inst placeholder) : ResultView env U Γ body arg out
  | unreadFallback (ps : List Nat) (raw : RawExpr) (placeholder : VExpr) (mask : Nat)
      (hr : toVExpr ps raw=some body)
      (hMask : SleanMetadata.ExactMask (eraseMetadata raw) mask)
      (hBit : mask.testBit 0=false)
      (hOut : out=body.inst placeholder) : ResultView env U Γ body arg out
  | converted (level : VLevel) :
      env.IsDefEq U Γ (body.inst arg) out (.sort level)→ResultView env U Γ body arg out

theorem result_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (e body arg out : VExpr)
    (v : ResultView env U Γ body arg out) (h : env.HasType U Γ e (body.inst arg)) :
    env.HasType U Γ e out := by
  cases v with
  | direct he => rw [he];exact h
  | unreadFast ps raw placeholder hr hMask hOut =>
    rw [hOut,source_fast_unread _ _ _ _ _ hr hMask]
    exact h
  | unreadFallback ps raw placeholder mask hr hMask hBit hOut =>
    rw [hOut,source_fallback_unread _ _ _ _ _ _ hr hMask hBit]
    exact h
  | converted l he => exact .defeqDF he h

/-- One actual successful source argument: ensure_pi type view, check_v of
argument, check_arg_v identity/conversion, then instantiated dependent
codomain. The actual native evaluation/readback must justify these fields;
this is not assuming source checker success alone is evidence. -/
structure AppStep (env : VEnv) (U : Nat) (Γ : List VExpr) (ft arg out : VExpr) where
  domain : VExpr
  body : VExpr
  piView : TypeView env U Γ ft (.forallE domain body)
  argType : VExpr
  argCheck : env.HasType U Γ arg argType
  argView : TypeView env U Γ argType domain
  resultView : ResultView env U Γ body arg out

theorem appstep_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (f ft arg out : VExpr)
    (hf : env.HasType U Γ f ft) (step : AppStep env U Γ ft arg out) :
    env.HasType U Γ (.app f arg) out := by
  have ff := view_typed _ _ _ _ _ _ step.piView hf
  have aa := view_typed _ _ _ _ _ _ step.argView step.argCheck
  exact result_typed _ _ _ _ _ _ _ step.resultView (.appDF ff aa)

def apps (f : VExpr) : List VExpr→VExpr
  | [] => f
  | a::as => apps (.app f a) as

theorem apps_append (f : VExpr) (a b : List VExpr) : apps f (a++b)=apps (apps f a) b := by
  induction a generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

inductive AppWalk (env : VEnv) (U : Nat) (Γ : List VExpr) : VExpr→VExpr→List VExpr→VExpr→Prop where
  | nil (f ft : VExpr) : AppWalk env U Γ f ft [] ft
  | cons {f ft a next out : VExpr} {as : List VExpr}
      (step : AppStep env U Γ ft a next)
      (later : AppWalk env U Γ (.app f a) next as out) :
      AppWalk env U Γ f ft (a::as) out

theorem appwalk_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (f ft : VExpr) (as : List VExpr) (out : VExpr)
    (hf : env.HasType U Γ f ft) (walk : AppWalk env U Γ f ft as out) :
    env.HasType U Γ (apps f as) out := by
  induction walk with
  | nil => exact hf
  | cons step later ih => exact ih (appstep_sound _ _ _ _ _ _ _ hf step)

theorem appwalk_append (env : VEnv) (U : Nat) (Γ : List VExpr) (f ft middle out : VExpr) (a b : List VExpr)
    (pre : AppWalk env U Γ f ft a middle)
    (post : AppWalk env U Γ (apps f a) middle b out) :
    AppWalk env U Γ f ft (a++b) out := by
  induction pre with
  | nil => exact post
  | cons step later ih => exact .cons step (ih post)

theorem appwalk_groups_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (f ft middle out : VExpr) (a b : List VExpr)
    (hf : env.HasType U Γ f ft) (pre : AppWalk env U Γ f ft a middle)
    (post : AppWalk env U Γ (apps f a) middle b out) :
    env.HasType U Γ (apps f (a++b)) out :=
  appwalk_sound _ _ _ _ _ _ _ hf (appwalk_append _ _ _ _ _ _ _ _ _ pre post)

/-- Shown native path finds longest previously checked prefix. Use exact
semantic key readback and the prior proven cache reachability, rather than
trust an arbitrary cached type. -/
def AppCacheJudg (env : VEnv) (U : Nat) (Γ : List VExpr) (read : Nat→Option VExpr)
    (_q : Request) (k : Nat) (t : VExpr) : Prop :=
  ∀ e,read k=some e→env.HasType U Γ e t

theorem shown_prefix_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (read : Nat→Option VExpr)
    (c : TypeCache VExpr) (q : Request) (k : Nat) (f middle out : VExpr) (a b : List VExpr) (effect : Bool)
    (rc : RustCheck.Reach (AppCacheJudg env U Γ read) c)
    (hitExact : hit c k q=some (middle,effect))
    (readExact : read k=some (apps f a))
    (rest : AppWalk env U Γ (apps f a) middle b out) :
    env.HasType U Γ (apps f (a++b)) out := by
  have hh : AppCacheJudg env U Γ read q k middle := reachable_hit _ _ _ _ _ _ rc hitExact
  rw [apps_append]
  exact appwalk_sound _ _ _ _ _ _ _ (hh _ readExact) rest

/-- Executable direct source-spine subset whose type checking is independently
proved by the already audited structural inference checker. No conversion
oracle, no reconstruction of unsupported actual WHNF steps. -/
def structuralWalk (env : VEnv) (U : Nat) (Γ : List VExpr) (ft : VExpr) : List VExpr→Option VExpr
  | [] => some ft
  | a::as => do
    let .forallE domain body ← some ft | none
    let argTy ← infer env U Γ a
    if argTy=domain then structuralWalk env U Γ (body.inst a) as else none

theorem structural_walk_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (ft : VExpr) (as : List VExpr) (out : VExpr)
    (h : structuralWalk env U Γ ft as=some out) (f : VExpr) : AppWalk env U Γ f ft as out := by
  induction as generalizing ft f with
  | nil => simp [structuralWalk] at h;subst out;exact .nil _ _
  | cons a as ih =>
    cases ft <;> simp [structuralWalk,Option.bind_eq_some_iff] at h
    case forallE domain body =>
      obtain ⟨argTy,hat,he,hh⟩ := h
      let step : AppStep env U Γ (.forallE domain body) a (body.inst a) :=
        ⟨domain,body,.identity rfl,argTy,infer_sound hat,.identity he,.direct rfl⟩
      exact .cons step (ih _ hh (.app f a))

def sourceAppStructural (env : VEnv) (U : Nat) (Γ : List VExpr) (head : VExpr) (args : List VExpr) : Option VExpr :=
  if parseApp ExactApp.appRust AppGrammar.appRust && parseApp ExactApp.argRust AppGrammar.argRust &&
    parseApp ExactApp.ensurePiRust AppGrammar.ensurePiRust then do
      let ft ← infer env U Γ head
      structuralWalk env U Γ ft args
  else none

theorem source_app_structural_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (head : VExpr) (args : List VExpr) (out : VExpr)
    (h : sourceAppStructural env U Γ head args=some out) :
    env.HasType U Γ (apps head args) out := by
  simp [sourceAppStructural,source_app,source_arg,source_ensure_pi,Option.bind_eq_some_iff] at h
  obtain ⟨ft,hf,hw⟩ := h
  exact appwalk_sound _ _ _ _ _ _ _ (infer_sound hf) (structural_walk_sound _ _ _ _ _ _ hw _)

#print axioms view_typed
#print axioms result_typed
#print axioms appstep_sound
#print axioms apps_append
#print axioms appwalk_sound
#print axioms appwalk_append
#print axioms appwalk_groups_typed
#print axioms shown_prefix_typed
#print axioms structural_walk_sound
#print axioms source_app_structural_typed
end RustApp
