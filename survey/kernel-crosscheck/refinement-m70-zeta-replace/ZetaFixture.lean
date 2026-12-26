import ZetaGate
namespace RustZeta
open RustByteGate CanonicalJson RustTypedReadback Lean4Lean RustApp RustCore RustEval RustIota RestrictedDependent SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def letBytes : List Nat := [123, 34, 109, 101, 116, 97, 34, 58, 123, 34, 101, 120, 112, 111, 114, 116, 101, 114, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58, 34, 108, 101, 97, 110, 52, 101, 120, 112, 111, 114, 116, 34, 44, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 51, 46, 49, 46, 48, 34, 125, 44, 34, 102, 111, 114, 109, 97, 116, 34, 58, 123, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 51, 46, 49, 46, 48, 34, 125, 44, 34, 108, 101, 97, 110, 34, 58, 123, 34, 103, 105, 116, 104, 97, 115, 104, 34, 58, 34, 56, 49, 57, 56, 49, 54, 98, 50, 101, 48, 97, 51, 98, 102, 52, 48, 53, 97, 102, 52, 53, 97, 101, 53, 99, 55, 97, 102, 50, 52, 57, 49, 100, 56, 102, 53, 98, 101, 101, 54, 34, 44, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 52, 46, 51, 51, 46, 49, 34, 125, 125, 125, 10, 123, 34, 105, 110, 34, 58, 49, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 84, 105, 110, 121, 76, 101, 116, 34, 125, 125, 10, 123, 34, 105, 110, 34, 58, 50, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 49, 44, 34, 115, 116, 114, 34, 58, 34, 105, 100, 34, 125, 125, 10, 123, 34, 105, 110, 34, 58, 51, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 80, 34, 125, 125, 10, 123, 34, 105, 101, 34, 58, 48, 44, 34, 115, 111, 114, 116, 34, 58, 48, 125, 10, 123, 34, 105, 110, 34, 58, 52, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 112, 34, 125, 125, 10, 123, 34, 98, 118, 97, 114, 34, 58, 48, 44, 34, 105, 101, 34, 58, 49, 125, 10, 123, 34, 98, 118, 97, 114, 34, 58, 49, 44, 34, 105, 101, 34, 58, 50, 125, 10, 123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 50, 44, 34, 110, 97, 109, 101, 34, 58, 52, 44, 34, 116, 121, 112, 101, 34, 58, 49, 125, 44, 34, 105, 101, 34, 58, 51, 125, 10, 123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 51, 44, 34, 110, 97, 109, 101, 34, 58, 51, 44, 34, 116, 121, 112, 101, 34, 58, 48, 125, 44, 34, 105, 101, 34, 58, 52, 125, 10, 123, 34, 105, 110, 34, 58, 53, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 113, 34, 125, 125, 10, 123, 34, 105, 101, 34, 58, 53, 44, 34, 108, 101, 116, 69, 34, 58, 123, 34, 98, 111, 100, 121, 34, 58, 49, 44, 34, 110, 97, 109, 101, 34, 58, 53, 44, 34, 110, 111, 110, 100, 101, 112, 34, 58, 102, 97, 108, 115, 101, 44, 34, 116, 121, 112, 101, 34, 58, 50, 44, 34, 118, 97, 108, 117, 101, 34, 58, 49, 125, 125, 10, 123, 34, 105, 101, 34, 58, 54, 44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 53, 44, 34, 110, 97, 109, 101, 34, 58, 52, 44, 34, 116, 121, 112, 101, 34, 58, 49, 125, 125, 10, 123, 34, 105, 101, 34, 58, 55, 44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 54, 44, 34, 110, 97, 109, 101, 34, 58, 51, 44, 34, 116, 121, 112, 101, 34, 58, 48, 125, 125, 10, 123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91, 50, 93, 44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91, 93, 44, 34, 110, 97, 109, 101, 34, 58, 50, 44, 34, 116, 121, 112, 101, 34, 58, 52, 44, 34, 118, 97, 108, 117, 101, 34, 58, 55, 125, 125, 10]
def letRows : List WRow := [
  .metadata [52,46,51,51,46,49] [56, 49, 57, 56, 49, 54, 98, 50, 101, 48, 97, 51, 98, 102, 52, 48, 53, 97, 102, 52, 53, 97, 101, 53, 99, 55, 97, 102, 50, 52, 57, 49, 100, 56, 102, 53, 98, 101, 101, 54],
  .nameStr 1 0 [84,105,110,121,76,101,116],
  .nameStr 2 1 [105,100],
  .nameStr 3 0 [80],
  .sort 0 0,
  .nameStr 4 0 [112],
  .bvar 1 0,
  .bvar 2 1,
  .pi 3 4 1 2 .default,
  .pi 4 3 0 3 .default,
  .nameStr 5 0 [113],
  .letE 5 5 2 1 1 false,
  .lam 6 4 1 5 .default,
  .lam 7 3 0 6 .default,
  .thm 2 4 7 [] [2]]
theorem exact_let_bytes : encodeRows letRows=letBytes := by cbv

def letTarget : Target := ⟨2,4,7,[],[2]⟩
def letRawType : RawExpr := .pi [.str [80]] (.sort .zero)
  (.pi [.str [112]] (.bvar 0) (.bvar 1) .default) .default
def letRawProof : RawExpr := .lam [.str [80]] (.sort .zero)
  (.lam [.str [112]] (.bvar 0) (.letE [.str [113]] (.bvar 1) (.bvar 0) (.bvar 0) false) .default) .default
def letType : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def letProof : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)))
def letOut : TypedTarget := ⟨letTarget,letRawType,letRawProof,letType,letProof⟩

theorem actual_let_read : readLetTarget letRows letTarget=some letOut := by
  simp only [readLetTarget,exact_model_replay]
  rfl

theorem original_fragment_rejects_let : readTarget letRows letTarget=none := by
  simp only [readTarget,exact_model_replay]
  rfl

theorem actual_let_check : checkTheorem VEnv.empty 0 letType letProof=true := by decide

def letPath : NamePath := [.str [84,105,110,121,76,101,116],.str [105,100]]

theorem actual_let_gate_exists :
    ∃ checked,gate letBytes letPath letRows=some checked ∧ checked.target=letTarget := by
  have ha : (gate letBytes letPath letRows).isSome=true := by
    simp only [gate,exact_let_bytes,exact_model_replay]
    rfl
  cases he : gate letBytes letPath letRows with
  | none => rw [he] at ha; contradiction
  | some checked =>
    have hm := (gate_sound _ _ _ _ he).2.2.2.1
    have ht : checked.target.nameId=2 ∧ checked.target.typeId=4 ∧
        checked.target.valueId=7 ∧ checked.target.levelParams=[] ∧ checked.target.all=[2] := by
      simpa [letRows] using hm
    cases htarget : checked.target with
    | mk n t v ls all =>
      simp [htarget] at ht
      obtain ⟨hn,ht,hv,hls,hall⟩ := ht
      subst n;subst t;subst v;subst ls;subst all
      exact ⟨checked,rfl,htarget⟩

theorem actual_let_gate : letTypedGate VEnv.empty letBytes letPath letRows=some letOut := by
  obtain ⟨out,h,he⟩ := actual_let_gate_exists
  unfold letTypedGate
  rw [h]
  change ((readLetTarget letRows out.target).bind fun r=>
    if checkTheorem VEnv.empty r.target.levelParams.length r.type r.value then some r else none)=some letOut
  rw [he,actual_let_read]
  change (if checkTheorem VEnv.empty 0 letType letProof then some letOut else none)=some letOut
  rw [actual_let_check]
  rfl

theorem actual_let_typed :
    VEnv.empty.HasType 0 [] letOut.type (.sort .zero) ∧
    VEnv.empty.HasType 0 [] letOut.value letOut.type :=
  (let_typed_gate_sound _ _ _ _ _ actual_let_gate).2.2.2.2

theorem actual_closed_let_step :
    sourceLetCheck VEnv.empty 0 [.bvar 0,.sort .zero] (.bvar 1) (.bvar 0) (.bvar 0)
      =some (.bvar 0,.bvar 1) := by
  simp only [sourceLetCheck,source_let_type,source_zeta,Bool.and_self,↓reduceIte]
  decide

theorem actual_let_reduction_typed :
    VEnv.empty.IsDefEq 0 [.bvar 0,.sort .zero]
      (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) (.bvar 0) (.bvar 1) :=
   source_let_check_sound _ _ _ _ _ _ _ _ actual_closed_let_step

#print axioms actual_let_gate_exists
#print axioms actual_let_gate
#print axioms actual_let_typed
#print axioms actual_closed_let_step
#print axioms actual_let_reduction_typed
#print axioms exact_let_bytes
#print axioms actual_let_read
#print axioms original_fragment_rejects_let
#print axioms actual_let_check
end RustZeta
