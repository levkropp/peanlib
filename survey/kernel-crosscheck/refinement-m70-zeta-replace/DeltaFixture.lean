import BoundTyped
import DeltaTyping
import DeltaSource
namespace RustDelta
open RustByteGate CanonicalJson RustTypedReadback Lean4Lean RustApp RustCore RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def deltaBytes : List Nat := [123, 34, 109, 101, 116, 97, 34, 58, 123, 34, 101, 120, 112, 111, 114, 116, 101, 114, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58, 34, 108, 101, 97, 110, 52, 101, 120, 112, 111, 114, 116, 34, 44, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 51, 46, 49, 46, 48, 34, 125, 44, 34, 102, 111, 114, 109, 97, 116, 34, 58, 123, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 51, 46, 49, 46, 48, 34, 125, 44, 34, 108, 101, 97, 110, 34, 58, 123, 34, 103, 105, 116, 104, 97, 115, 104, 34, 58, 34, 56, 49, 57, 56, 49, 54, 98, 50, 101, 48, 97, 51, 98, 102, 52, 48, 53, 97, 102, 52, 53, 97, 101, 53, 99, 55, 97, 102, 50, 52, 57, 49, 100, 56, 102, 53, 98, 101, 101, 54, 34, 44, 34, 118, 101, 114, 115, 105, 111, 110, 34, 58, 34, 52, 46, 51, 51, 46, 49, 34, 125, 125, 125, 10, 123, 34, 105, 110, 34, 58, 49, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 84, 105, 110, 121, 68, 101, 108, 116, 97, 34, 125, 125, 10, 123, 34, 105, 110, 34, 58, 50, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 49, 44, 34, 115, 116, 114, 34, 58, 34, 105, 100, 34, 125, 125, 10, 123, 34, 105, 110, 34, 58, 51, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 117, 34, 125, 125, 10, 123, 34, 105, 108, 34, 58, 49, 44, 34, 112, 97, 114, 97, 109, 34, 58, 51, 125, 10, 123, 34, 105, 110, 34, 58, 52, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 65, 34, 125, 125, 10, 123, 34, 105, 101, 34, 58, 48, 44, 34, 115, 111, 114, 116, 34, 58, 49, 125, 10, 123, 34, 105, 110, 34, 58, 53, 44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114, 34, 58, 34, 97, 34, 125, 125, 10, 123, 34, 98, 118, 97, 114, 34, 58, 48, 44, 34, 105, 101, 34, 58, 49, 125, 10, 123, 34, 98, 118, 97, 114, 34, 58, 49, 44, 34, 105, 101, 34, 58, 50, 125, 10, 123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 50, 44, 34, 110, 97, 109, 101, 34, 58, 53, 44, 34, 116, 121, 112, 101, 34, 58, 49, 125, 44, 34, 105, 101, 34, 58, 51, 125, 10, 123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 51, 44, 34, 110, 97, 109, 101, 34, 58, 52, 44, 34, 116, 121, 112, 101, 34, 58, 48, 125, 44, 34, 105, 101, 34, 58, 52, 125, 10, 123, 34, 105, 101, 34, 58, 53, 44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 49, 44, 34, 110, 97, 109, 101, 34, 58, 53, 44, 34, 116, 121, 112, 101, 34, 58, 49, 125, 125, 10, 123, 34, 105, 101, 34, 58, 54, 44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58, 53, 44, 34, 110, 97, 109, 101, 34, 58, 52, 44, 34, 116, 121, 112, 101, 34, 58, 48, 125, 125, 10, 123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91, 50, 93, 44, 34, 104, 105, 110, 116, 115, 34, 58, 123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58, 49, 125, 44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91, 51, 93, 44, 34, 110, 97, 109, 101, 34, 58, 50, 44, 34, 115, 97, 102, 101, 116, 121, 34, 58, 34, 115, 97, 102, 101, 34, 44, 34, 116, 121, 112, 101, 34, 58, 52, 44, 34, 118, 97, 108, 117, 101, 34, 58, 54, 125, 125, 10]
def deltaRows : List WRow := [
  .metadata [52,46,51,51,46,49] [56, 49, 57, 56, 49, 54, 98, 50, 101, 48, 97, 51, 98, 102, 52, 48, 53, 97, 102, 52, 53, 97, 101, 53, 99, 55, 97, 102, 50, 52, 57, 49, 100, 56, 102, 53, 98, 101, 101, 54],
  .nameStr 1 0 [84,105,110,121,68,101,108,116,97],
  .nameStr 2 1 [105,100],
  .nameStr 3 0 [117],
  .levelParam 1 3,
  .nameStr 4 0 [65],
  .sort 0 1,
  .nameStr 5 0 [97],
  .bvar 1 0,
  .bvar 2 1,
  .pi 3 5 1 2 .default,
  .pi 4 4 0 3 .default,
  .lam 5 5 1 1 .default,
  .lam 6 4 0 5 .default,
  .defn 2 4 6 [3] [2] (.regular 1) .safe]
theorem exact_delta_bytes : encodeRows deltaRows=deltaBytes := by cbv

def deltaTarget : Target := ⟨2,4,6,[3],[2]⟩
def typeRaw : RawExpr := .pi [.str [65]] (.sort (.param 3))
  (.pi [.str [97]] (.bvar 0) (.bvar 1) .default) .default
def valueRaw : RawExpr := .lam [.str [65]] (.sort (.param 3))
  (.lam [.str [97]] (.bvar 0) (.bvar 0) .default) .default
def ci : VConstant := ⟨1,.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))⟩
def value : VExpr := .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))
def typedOut : TypedTarget := ⟨deltaTarget,typeRaw,valueRaw,ci.type,value⟩
theorem delta_read_exact : readTarget deltaRows deltaTarget=some typedOut := by
  simp only [readTarget,exact_model_replay]
  rfl

def sourceCheckedDefinition (env : VEnv) (n : Name) (ci : VConstant) (value : VExpr) : Option VEnv :=
  if parseApp ExactDelta.safeRust DeltaGrammar.safeRust &&
     parseApp ExactDelta.headerRust DeltaGrammar.headerRust &&
     parseApp ExactDelta.valueRust DeltaGrammar.valueRust
  then checkedDefinition env n ci value else none

theorem source_definition_sound (env next : VEnv) (n : Name) (ci : VConstant) (v : VExpr)
    (ho : env.Ordered) (h : sourceCheckedDefinition env n ci v=some next) :
    next.Ordered ∧ next.defeqs (definitionEq n ci v) ∧ env≤next := by
  simp only [sourceCheckedDefinition,source_safe,source_decl_header,source_decl_value,Bool.and_self,↓reduceIte] at h
  exact checked_definition_sound _ _ _ _ _ ho h

def deltaEnv : VEnv := (checkedDefinition VEnv.empty `TinyDelta.id ci value).getD VEnv.empty
theorem actual_definition_accept : sourceCheckedDefinition VEnv.empty `TinyDelta.id ci value=some deltaEnv := by
  simp only [sourceCheckedDefinition,source_safe,source_decl_header,source_decl_value,Bool.and_self,↓reduceIte]
  rfl

#print axioms exact_delta_bytes
#print axioms delta_read_exact
#print axioms source_definition_sound
#print axioms actual_definition_accept
end RustDelta
