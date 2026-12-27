import Replay
import CleanClasses
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Nat
namespace Peanlib.CloudNatCancelMul
open Peanlib.CloudCleanNatClasses
theorem exactCancel : @IsCancelMulZero Nat instMulNat zeroCF where
 mul_left_cancel_of_ne_zero := by intro c hc a b h; change c*a=c*b at h; rw [Nat.mul_comm c a,Nat.mul_comm c b] at h; exact Replay.exportedNegative a b c hc h
 mul_right_cancel_of_ne_zero := by intro c hc a b h; exact Replay.exportedNegative a b c hc h
theorem exactAddTorsion : @IsAddTorsionFree Nat addMonoid where
 nsmul_right_injective := by
  intro c hc a b h
  change c*a=c*b at h
  rw [Nat.mul_comm c a,Nat.mul_comm c b] at h
  exact Replay.exportedNegative a b c hc h
#print axioms exactCancel
#print axioms exactAddTorsion
end Peanlib.CloudNatCancelMul
