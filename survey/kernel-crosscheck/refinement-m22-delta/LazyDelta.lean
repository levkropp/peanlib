import ConversionSource
import LevelContracts
open Lean4Lean
namespace SleanDelta
variable {env : VEnv} {U : Nat} {G : List VExpr}

/-- Accepted delta unfold assembles exact source args after closed,
universe-instantiated definition head. The head's definitional equality
is obtained only from the authenticated checked declaration definition
or stock proof irrelevance (never arbitrary candidate equality). -/
theorem unfold_apps (hDef : env.IsDefEq U G head value F)
    (typed : SleanConv.ArgTypes env U G F args T) :
    env.IsDefEq U G (SleanConv.apps head args) (SleanConv.apps value args) T := by
  induction typed generalizing head value with
  | nil => exact hDef
  | cons ha _ ih =>
    simp only [SleanConv.apps,List.foldl_cons]
    exact ih (.appDF hDef ha)

/-- Steps of lazy_delta_step_in may unfold/projection-reduce left, right,
or both. Each exact successful source reduction must independently
prove typed definitional equality; selection by reducibility hints
only chooses which equality step is taken. -/
inductive Trace (env : VEnv) (U : Nat) (G : List VExpr) (A : VExpr) :
    VExpr → VExpr → VExpr → VExpr → Prop where
  | same : Trace env U G A t s t s
  | left : Trace env U G A t s t' s' → env.IsDefEq U G t' t'' A →
      Trace env U G A t s t'' s'
  | right : Trace env U G A t s t' s' → env.IsDefEq U G s' s'' A →
      Trace env U G A t s t' s''
  | both : Trace env U G A t s t' s' → env.IsDefEq U G t' t'' A →
      env.IsDefEq U G s' s'' A → Trace env U G A t s t'' s''

theorem Trace.readback (tr : Trace env U G A t s r q)
    (ht : env.HasType U G t A) (hs : env.HasType U G s A) :
    env.IsDefEq U G t r A ∧ env.IsDefEq U G s q A := by
  induction tr with
  | same => exact ⟨ht,hs⟩
  | left _ h ih => exact ⟨.trans ih.1 h,ih.2⟩
  | right _ h ih => exact ⟨ih.1,.trans ih.2 h⟩
  | both _ h k ih => exact ⟨.trans ih.1 h,.trans ih.2 k⟩

theorem Trace.accept (tr : Trace env U G A t s r q)
    (ht : env.HasType U G t A) (hs : env.HasType U G s A)
    (equal : env.IsDefEq U G r q A) :
    env.IsDefEq U G t s A := by
  have h := tr.readback ht hs
  exact .trans h.1 (.trans equal (.symm h.2))

/-- The boolean shortcut after WHNF only grants true when exact
Bool.true at the stock-authenticated Bool type is reached. -/
theorem bool_true_accept (h : env.IsDefEq U G t (.const ``Bool.true []) (.const ``Bool [])) :
    env.IsDefEq U G t (.const ``Bool.true []) (.const ``Bool []) := h

/-- lazy_delta_proj: after unfolding the structures, projection
congruence is a dependent function application in the VExpr abstraction.
The stock primitive-projection ↔ wrapper mapping (M19/M21 exact examples)
must be given separately for the projection under consideration. -/
theorem proj_congr (hp : env.HasType U G projection (.forallE D B))
    (h : env.IsDefEq U G t s D) :
    env.IsDefEq U G (.app projection t) (.app projection s) (B.inst t) :=
  .appDF hp h

theorem trace_proj (tr : Trace env U G D t s r q)
    (ht : env.HasType U G t D) (hs : env.HasType U G s D)
    (equal : env.IsDefEq U G r q D)
    (hp : env.HasType U G projection (.forallE D B)) :
    env.IsDefEq U G (.app projection t) (.app projection s) (B.inst t) :=
  proj_congr hp (tr.accept ht hs equal)

/-- Structural same-definition argument shortcut: exact constant head
and rank-aware universe tuple, then source last-first argument comparison
with dependent type alignment. -/
theorem equal_by_arguments (rank unrank : Nat→Nat) (hinv : ∀ i < U, unrank (rank i) = i)
    (ha : ∀ l ∈ la, VLevel.WF U l) (hb : ∀ l ∈ lb, VLevel.WF U l)
    (hls : SleanLevelContracts.rankedLevelsEq rank la lb = true)
    (hc : env.constants c = some ci) (arity : la.length = ci.uvars)
    (typed : SleanConv.ArgTypes env U G (ci.type.instL la) args T)
    (eq : VExpr → VExpr → Bool)
    (pairSound : ∀ {a b A}, eq a b = true → env.HasType U G a A → env.IsDefEq U G a b A)
    (hargs : SleanConv.sourceArgs eq args bs = true) :
    env.IsDefEq U G (SleanConv.apps (.const c la) args)
      (SleanConv.apps (.const c lb) bs) T :=
  SleanConv.sourceArgs_sound eq pairSound typed hargs
    (SleanLevelContracts.rankedConstant_sound rank unrank hinv ha hb hls hc arity)

#print axioms unfold_apps
#print axioms Trace.readback
#print axioms Trace.accept
#print axioms bool_true_accept
#print axioms proj_congr
#print axioms trace_proj
#print axioms equal_by_arguments
end SleanDelta