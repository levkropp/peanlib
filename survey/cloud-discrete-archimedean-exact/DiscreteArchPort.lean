import WordPort
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudDiscreteArch
open Peanlib.CloudNatCastMapPrime
local instance (priority:=4000) cleanNatACM : AddCommMonoid Nat where
  add := Nat.add
  add_assoc := Nat.add_assoc
  zero := Nat.zero
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  nsmul := Nat.mul
  nsmul_zero := Nat.zero_mul
  nsmul_succ := Nat.succ_mul
  add_comm := Nat.add_comm
local instance (priority:=4000) cleanNatAM : AddMonoid Nat := cleanNatACM.toAddMonoid
private theorem natMulBound (n m:Nat) (hm:0<m) : n≤n*m := by
  refine propagate (fun n=>n≤n*m) ?_ ?_ n
  · rw [Nat.zero_mul]
  · intro k ih
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih hm
private theorem nsmulNat (n m:Nat):n • m=n*m := by
  refine propagate (fun n=>n • m=n*m) ?_ ?_ n
  · rw [zero_nsmul,Nat.zero_mul]
  · intro k ih
    rw [succ_nsmul,ih,Nat.succ_mul]
theorem natArch : Archimedean Nat := ⟨fun n m h=>⟨n,by
  rw [nsmulNat];exact natMulBound n m h⟩⟩
end Peanlib.CloudDiscreteArch
