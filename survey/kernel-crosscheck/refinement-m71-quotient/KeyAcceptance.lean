import DefEqReach
namespace RustSame
open Lean4Lean RustApp
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem source_key_branch_accept (db : Readback) (core : VExpr→VExpr→Bool)
    (s : EqState) (s1 s2 : KeyState) (most t u k : Nat) (bt bu : Bool) (ht hu : UInt64)
    (ne : t≠u) (a : keyStep db s.keys t bt ht=some (k,s1))
    (b : keyStep db s1 u bu hu=some (k,s2)) :
    defeqStep db core s most t u bt bu ht hu=some {s with keys:=s2} := by
  simp only [defeqStep,source_defeq,source_before,source_miss,Bool.and_self,↓reduceIte,ne]
  rw [a]
  change ((keyStep db s1 u bu hu).bind fun (ku,s2)=>afterKeys db core {s with keys:=s2} most t u k ku)=some {s with keys:=s2}
  rw [b]
  simp [afterKeys]

#print axioms source_key_branch_accept
end RustSame
