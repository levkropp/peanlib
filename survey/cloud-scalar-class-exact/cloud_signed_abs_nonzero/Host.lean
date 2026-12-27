import Replay
import SignedEncoding
import IntSemantic
import Mathlib.Data.Nat.Init
namespace Peanlib.CloudIntAbsNe
open Peanlib.SignedEncoding
theorem exact (n:Int) [h:NeZero n] : NeZero n.natAbs := by
 let c:=encode n
 have hd : decode c ≠ decode (natCode 0) := by rw [show decode c=n from decode_encode n,natCode_correct]; exact h.out
 have he : ¬Eqv c (natCode 0) := fun eq=> hd ((eqv_iff _ _).mp eq)
 have H : c.pos+c.neg≠0 := Replay.exportedNegative c.pos c.neg he
 have hv := natAbs_correct c (encode_normal n)
 rw [show decode c=n from decode_encode n] at hv
 exact ⟨fun z=>H (hv.symm.trans z)⟩
#print axioms exact
end Peanlib.CloudIntAbsNe
