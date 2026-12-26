import EnvSegments
import Trim
namespace RustEval
open Lean4Lean RustApp RustTypedReadback SleanMetadata
set_option maxHeartbeats 8000000

/-- Supported fast trim branch with exact bounded native metadata. Large
range/sparse fallback is rejected; the logical executor never trusts a
caller-provided mask or invents an unread value. -/
def sourceFastTrim (raw : RawExpr) (env : PartialEnv) : Option PartialEnv := do
  if parseApp ExactEval.closureRust EvalGrammar.closureRust then
    let e := eraseMetadata raw
    let k := nativeRange (build e)
    if k=wordMax then none else
    let mask ← nativeSupportMask (build e)
    some (trim mask.testBit env k)
  else none

theorem source_fast_trim_sound (raw : RawExpr) (ps : List Nat) (e : VExpr)
    (env out : PartialEnv) (hr : toVExpr ps raw=some e)
    (h : sourceFastTrim raw env=some out) :
    evalReadback out e=evalReadback env e := by
  unfold sourceFastTrim at h
  rw [source_closure] at h
  simp only [↓reduceIte] at h
  split at h
  · cases h
  · rename_i hk
    change ((nativeSupportMask (build (eraseMetadata raw))).bind fun mask=>some (trim mask.testBit env (nativeRange (build (eraseMetadata raw)))))=some out at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨mask,hm,he⟩ := h
    cases he
    have boundExact : nativeRange (build (eraseMetadata raw))=mathematicalRange (eraseMetadata raw) :=
      (build_range_exact _).resolve_left hk
    apply trim_exact
    · intro i hi
      rw [boundExact]
      exact reads_lt_range _ _ ((translated_reads _ _ _ hr i).trans hi)
    · intro i hi
      exact (support_mask_exact _ _ hm i).trans ((translated_reads _ _ _ hr i).trans hi)

/-- Source ordinary inst_miss mode: an exact live env is read, a new value
is pushed via the checked append-or-exact-match envelope, and the body
with universe args previously instantiated is evaluated by readback. -/
def sourceOrdinaryInst (arena : EnvArena) (base : Nat) (body x : VExpr) (reuse : Option Nat) :
    Option (EnvArena × Nat × VExpr) := do
  if parseApp ExactApp.instMissRust AppGrammar.instMissRust && parseApp ExactEval.evalRust EvalGrammar.evalRust && parseApp ExactEval.missRust EvalGrammar.missRust then
    let (next,id) ← sourcePush arena base x reuse
    let env ← next[id]?
    let out ← evalReadback env body
    pure (next,id,out)
  else none

theorem source_ordinary_inst (arena next : EnvArena) (base id : Nat) (body x out : VExpr)
    (reuse : Option Nat) (h : sourceOrdinaryInst arena base body x reuse=some (next,id,out)) :
    ∃ env,arena[base]?=some env ∧ next[id]?=some (pushEnv env x) ∧
      evalReadback (pushEnv env x) body=some out ∧
      ∀ i,i<arena.length→next[i]?=arena[i]? := by
  simp [sourceOrdinaryInst,source_inst_miss,source_eval,source_eval_miss,Option.bind_eq_some_iff] at h
  obtain ⟨n,i,hn,env,he,r,hr,hnn,hii,hrr⟩ := h
  subst n;subst i;subst r
  obtain ⟨old,hold,hnew,hkeep⟩ := source_push_readback _ _ _ _ _ _ hn
  rw [hnew] at he
  cases he
  exact ⟨old,hold,hnew,hr,hkeep⟩

theorem ordinary_inst_independent (arena next : EnvArena) (base id : Nat) (body x out : VExpr)
    (reuse : Option Nat) (env : PartialEnv) (σ : VExpr.Subst) (underOut : VExpr)
    (h : sourceOrdinaryInst arena base body x reuse=some (next,id,out))
    (he : arena[base]?=some env) (agreement : Agrees env σ)
    (underRead : evalReadback (under env) body=some underOut) :
    underOut.inst x=out := by
  obtain ⟨e,hee,_,hp,_⟩ := source_ordinary_inst _ _ _ _ _ _ _ _ h
  rw [he] at hee
  cases hee
  exact exact_partial_inst _ _ _ _ _ _ agreement underRead hp

#print axioms source_fast_trim_sound
#print axioms source_ordinary_inst
#print axioms ordinary_inst_independent
end RustEval
