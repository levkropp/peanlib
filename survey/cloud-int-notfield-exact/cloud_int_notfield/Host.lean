import Replay
import CleanIntRing
import Mathlib.Algebra.Ring.Int.Field
namespace Peanlib.CloudIntNotField
open Peanlib.SignedEncoding Peanlib.Compare
theorem exact : ¬ @IsField Int Peanlib.CleanIntRing.semiring := by
 intro h
 have twoNZ: (Int.ofNat 2)≠0 := fun e=>Replay.exportedNegative (fun ne _=>ne (congrArg Int.toNat e).symm)
 obtain ⟨b,hb⟩ := h.mul_inv_cancel (a:=Int.ofNat 2) twoNZ
 let x:=encode b
 have eq:Eqv (rawMul (natCode 2) x) (natCode 1) := (eqv_iff _ _).mpr (by
  rw [rawMul_correct,natCode_correct,natCode_correct,show decode x=b from decode_encode b]
  exact hb)
 exact Replay.exportedNegative (fun _ ne=>ne x.pos x.neg eq)
#print axioms exact
end Peanlib.CloudIntNotField
