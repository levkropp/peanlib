import DeltaFixture
import TypedTree
namespace RustDelta
open RustByteGate CanonicalJson RustTypedReadback Lean4Lean RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Cold, non-loader safe ordinary definition unfolding. The externally
specified exact published definition is checked by sourceCheckedDefinition;
no theorem/opaque/unsafe/unvalidated source value can enter this path. -/
def sourceDelta (n : Name) (ci : VConstant) (value : VExpr) (e : VExpr) : Option VExpr :=
  if parseApp ExactDelta.infoRust DeltaGrammar.infoRust &&
     parseApp ExactDelta.memoRust DeltaGrammar.memoRust &&
     parseApp ExactDelta.selectRust DeltaGrammar.selectRust then
    match (rawSpine e).1 with
    | .const c ls =>
      if c=n && ls.length=ci.uvars then some (apps (value.instL ls) (rawSpine e).2.reverse)
      else none
    | _=>none
  else none

theorem source_delta_sound (env next : VEnv) (n : Name) (ci : VConstant) (value : VExpr)
    (ordered : env.Ordered) (hd : checkedDefinition env n ci value=some next)
    (U : Nat) (Γ : List VExpr) (e out A : VExpr)
    (h : sourceDelta n ci value e=some out)
    (hw : ∀ ls, (rawSpine e).1=.const n ls →
      (∀ l∈ls,l.WF U) ∧ structuralWalk next U Γ (ci.type.instL ls) (rawSpine e).2.reverse=some A) :
    next.IsDefEq U Γ e out A := by
  simp only [sourceDelta,source_delta_info,source_delta_memo,source_delta_select,Bool.and_self,↓reduceIte] at h
  have he := raw_spine_exact e
  cases hf : (rawSpine e).1 <;> simp [hf] at h
  case const c ls =>
    obtain ⟨⟨hn,hl⟩,ho⟩ := h
    subst c;subst out
    have ⟨hls,hwalk⟩ := hw _ hf
    have hs := checked_delta_apply env next n ci value ordered hd U Γ ls (rawSpine e).2.reverse A hls hl hwalk
    rw [←hf,he] at hs
    exact hs

def actualDeltaExpr : VExpr := apps (.const `TinyDelta.id [.param 0]) [.bvar 1,.bvar 0]
def actualDeltaOut : VExpr := apps (value.instL [.param 0]) [.bvar 1,.bvar 0]
def actualDeltaCtx : List VExpr := [.bvar 0,.sort (.param 0)]
def actualDeltaType : VExpr := .bvar 1

theorem actual_delta_reduce : sourceDelta `TinyDelta.id ci value actualDeltaExpr=some actualDeltaOut := by
  simp only [sourceDelta,source_delta_info,source_delta_memo,source_delta_select,Bool.and_self,↓reduceIte]
  decide

theorem actual_delta_walk :
    structuralWalk deltaEnv 1 actualDeltaCtx (ci.type.instL [.param 0]) [.bvar 1,.bvar 0]=some actualDeltaType := by decide

theorem actual_delta_typed :
    deltaEnv.IsDefEq 1 actualDeltaCtx actualDeltaExpr actualDeltaOut actualDeltaType := by
  apply checked_delta_apply (env:=VEnv.empty) (ci:=ci) (value:=value) (ordered:=.empty)
  · rfl
  · exact singleton_param_wf
  · rfl
  · exact actual_delta_walk

theorem actual_delta_wrong_name : sourceDelta `TinyDelta.missing ci value actualDeltaExpr=none := by
  simp only [sourceDelta,source_delta_info,source_delta_memo,source_delta_select,Bool.and_self,↓reduceIte]
  decide
theorem actual_delta_wrong_arity : sourceDelta `TinyDelta.id ci value (.const `TinyDelta.id [])=none := by
  simp only [sourceDelta,source_delta_info,source_delta_memo,source_delta_select,Bool.and_self,↓reduceIte]
  decide

#print axioms source_delta_sound
#print axioms actual_delta_reduce
#print axioms actual_delta_walk
#print axioms actual_delta_typed
#print axioms actual_delta_wrong_name
#print axioms actual_delta_wrong_arity
end RustDelta
