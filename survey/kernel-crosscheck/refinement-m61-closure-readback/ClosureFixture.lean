import ClosureLink
import EvalSpine
import AppFixture
namespace RustEval
open Lean4Lean RustApp RustTypedReadback
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def captured : PartialEnv := [some (.bvar 1)]
def pushed : PartialEnv := [some (.bvar 0),some (.bvar 1)]
def opened : PartialEnv := [some (.bvar 0),some (.bvar 2)]
def initial : EnvArena := [captured]
def actualClosureBody : VExpr := apps actualHead actualArgs
def openedBody : VExpr := .app (.app actualHead (.bvar 2)) (.bvar 0)
def capturedSub : VExpr.Subst := VExpr.Subst.id.cons (.bvar 1)

theorem original_body_exact : secondValue=.lam (.sort .zero) (.lam (.bvar 0) actualClosureBody) := rfl

theorem capture_agreement : Agrees captured capturedSub := by
  intro i v h
  cases i with
  | zero =>
    simp [captured,lookup] at h
    subst v
    rfl
  | succ i => simp [captured,lookup] at h

theorem genuine_open_read : evalReadback (under captured) actualClosureBody=some openedBody := by rfl

theorem genuine_inst_read :
    sourceOrdinaryInst initial 0 actualClosureBody (.bvar 0) none=some ([captured,pushed],1,actualClosureBody) := by
  simp only [sourceOrdinaryInst,source_inst_miss,source_eval,source_eval_miss,Bool.and_self,↓reduceIte,
    sourcePush,source_push]
  rfl

theorem genuine_inst_semantic : openedBody.inst (.bvar 0)=actualClosureBody := by
  exact ordinary_inst_independent _ _ _ _ _ _ _ _ _ _ _ genuine_inst_read rfl capture_agreement genuine_open_read

theorem genuine_spine_eval : sourceAppEval pushed actualClosureBody=some actualClosureBody := by
  rw [source_app_eval_exact]
  rfl

theorem genuine_read_reject :
    sourceRead [captured] 0 1=none := by
  simp only [sourceRead,source_read,source_env_get,Bool.and_self,↓reduceIte]
  rfl
theorem genuine_wrong_reuse_reject :
    sourceOrdinaryInst initial 0 actualClosureBody (.bvar 0) (some 0)=none := by
  simp only [sourceOrdinaryInst,source_inst_miss,source_eval,source_eval_miss,Bool.and_self,↓reduceIte,
    sourcePush,source_push]
  rfl

#print axioms original_body_exact
#print axioms capture_agreement
#print axioms genuine_open_read
#print axioms genuine_inst_read
#print axioms genuine_inst_semantic
#print axioms genuine_spine_eval
#print axioms genuine_read_reject
#print axioms genuine_wrong_reuse_reject
end RustEval
