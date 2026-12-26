import Session
import ExactCachePolicy
namespace RustScope
set_option maxRecDepth 4096

def matchTokens (src : List Nat) (ts : List String) : Bool :=
  lex src=some (RustLevelFlags.tokens ts)

theorem source_size : matchTokens ExactCachePolicy.sizeRust
    ["const","LEVEL_OK",":","usize","=","1","<","<","10",";"]=true := by rfl
theorem source_initial : matchTokens ExactCachePolicy.initRust
    ["level_ok",":","Box",":",":","new","(","[","(","u32",":",":","MAX",",","u32",":",":","MAX",")",";","LEVEL_OK","]",")",","]=true := by rfl
theorem source_reset : matchTokens ExactCachePolicy.clearRust
    ["self",".","level_ok",".","fill","(","(","u32",":",":","MAX",",","u32",":",":","MAX",")",")",";"]=true := by rfl
theorem source_has_flag : matchTokens ExactCachePolicy.hasParamRust
    ["pub","fn","has_param","(","&","self",")","-",">","bool","{","self",".","flags","&","LEVEL_HAS_PARAM","!","=","0","}"]=true := by rfl
theorem source_flag_const : matchTokens ExactCachePolicy.flagRust
    ["pub","const","LEVEL_HAS_PARAM",":","u8","=","1",";"]=true := by rfl

def sentinel : Key := (4294967295,4294967295)
def nativeSlot (m : Memo) (i : Nat) : Key := (m i).getD sentinel

theorem live_not_sentinel (k : Key) (h : liveKey k=true) : k≠sentinel := by
  intro he
  subst k
  have hf : liveKey sentinel=false := by decide
  rw [hf] at h
  cases h

theorem sentinel_hit_exact (m : Memo) (i : Nat) (k : Key) (h : liveKey k=true) :
    nativeSlot m i=k ↔ m i=some k := by
  unfold nativeSlot
  cases hm : m i
  · simp [Ne.symm (live_not_sentinel k h)]
  · simp

theorem native_empty_no_hit (k : Key) (h : liveKey k=true) :
    nativeSlot emptyMemo (slot k)≠k := by
  intro hh
  have hp := (sentinel_hit_exact emptyMemo (slot k) k h).mp hh
  cases hp

theorem mutated_undef_rejected : parse .undefParam (ExactScope.undefRust++[59])=none := by rfl

#print axioms source_size
#print axioms source_initial
#print axioms source_reset
#print axioms source_has_flag
#print axioms source_flag_const
#print axioms live_not_sentinel
#print axioms sentinel_hit_exact
#print axioms native_empty_no_hit
#print axioms mutated_undef_rejected
end RustScope
