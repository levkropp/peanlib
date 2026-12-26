import TinyRead
import Theorems
import ChainBytes
import NameConcrete
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def chainPathFirst : NamePath := [.str [84,105,110,121,67,104,97,105,110],.str [102,105,114,115,116]]
def chainPathSecond : NamePath := [.str [84,105,110,121,67,104,97,105,110],.str [115,101,99,111,110,100]]
def chainFirst : Target := ⟨2,4,6,[],[2]⟩
def chainSecond : Target := ⟨5,4,11,[],[5]⟩
def secondRawValue : RawExpr := .lam [.str [80]] (.sort .zero)
    (.lam [.str [104]] (.bvar 0) (.app (.app (.constant chainPathFirst []) (.bvar 1)) (.bvar 0)) .default) .default
def secondValue : VExpr := .lam (.sort .zero) (.lam (.bvar 0)
    (.app (.app (.const `TinyChain.first []) (.bvar 1)) (.bvar 0)))
def chainFirstOut : TypedTarget := ⟨chainFirst,tinyRawType,tinyRawValue,idType,idProof⟩
def chainSecondOut : TypedTarget := ⟨chainSecond,tinyRawType,secondRawValue,idType,secondValue⟩

theorem chain_first_name : decodeName chainPathFirst=some `TinyChain.first := by simp [decodeName,decodeNameAux,chainPathFirst,chain_parent_part,chain_first_part]
theorem chain_second_name : decodeName chainPathSecond=some `TinyChain.second := by simp [decodeName,decodeNameAux,chainPathSecond,chain_parent_part,chain_second_part]

theorem chain_first_read : readTarget chainRows chainFirst=some chainFirstOut := by
  simp only [readTarget,exact_model_replay]
  rfl

theorem chain_second_read : readTarget chainRows chainSecond=some chainSecondOut := by
  simp only [readTarget,exact_model_replay]
  change ((toVExpr [] secondRawValue).bind fun ev=>some ⟨chainSecond,tinyRawType,secondRawValue,idType,ev⟩)=some chainSecondOut
  have hv : toVExpr [] secondRawValue=some secondValue := by
    simp [secondRawValue,toVExpr,chain_first_name,RustCheck.translate,secondValue]
  rw [hv]
  rfl

def firstEnv : VEnv := ⟨fun n=>if n=`TinyChain.first then some ⟨0,idType⟩ else none,fun _=>False⟩
def secondEnv : VEnv := ⟨fun n=>if n=`TinyChain.second then some ⟨0,idType⟩ else firstEnv.constants n,fun _=>False⟩

theorem chain_first_check : checkTheorem VEnv.empty 0 idType idProof=true := by decide
theorem chain_second_check : checkTheorem firstEnv 0 idType secondValue=true := by decide
theorem chain_second_unknown_rejected : checkTheorem VEnv.empty 0 idType secondValue=false := by decide

#print axioms chain_first_name
#print axioms chain_second_name
#print axioms chain_first_read
#print axioms chain_second_read
#print axioms chain_first_check
#print axioms chain_second_check
#print axioms chain_second_unknown_rejected
end RustTypedReadback
