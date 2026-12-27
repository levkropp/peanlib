import Replay
import CleanIntRing
import CloudFinAMO
import Mathlib.Data.ZMod.Basic
namespace Peanlib.CloudZModCharP
open Peanlib.Compare Peanlib.CloudFinAMO
abbrev intAMO := Peanlib.CleanIntRing.addWithOne
def finAMOs (m:Nat) : AddMonoidWithOne (Fin m.succ) := @finAMO m.succ ⟨fun h=>Nat.noConfusion h⟩
def zAMO (n:Nat) : AddMonoidWithOne (ZMod n) where
  add := Nat.casesOn n intAMO.add (fun m => (finAMOs m).add)
  add_assoc := by cases n with | zero => exact intAMO.add_assoc | succ m => exact (finAMOs m).add_assoc
  zero := Nat.casesOn n intAMO.zero (fun m => (finAMOs m).zero)
  zero_add := by cases n with | zero => exact intAMO.zero_add | succ m => exact (finAMOs m).zero_add
  add_zero := by cases n with | zero => exact intAMO.add_zero | succ m => exact (finAMOs m).add_zero
  nsmul := Nat.casesOn n intAMO.nsmul (fun m => (finAMOs m).nsmul)
  nsmul_zero := by cases n with | zero => exact intAMO.nsmul_zero | succ m => exact (finAMOs m).nsmul_zero
  nsmul_succ := by cases n with | zero => exact intAMO.nsmul_succ | succ m => exact (finAMOs m).nsmul_succ
  one := Nat.casesOn n intAMO.one (fun m => (finAMOs m).one)
  natCast := Nat.casesOn n intAMO.natCast (fun m => (finAMOs m).natCast)
  natCast_zero := by cases n with | zero => exact intAMO.natCast_zero | succ m => exact (finAMOs m).natCast_zero
  natCast_succ := by cases n with | zero => exact intAMO.natCast_succ | succ m => exact (finAMOs m).natCast_succ
theorem zeroPA (p a:Nat) : a%p=0%p ↔ p∣a :=
  (nBiIff (nModEqIff p a 0) (nDvdIff p a)).mp (Replay.exportedNegative p a)
theorem charP : ∀ n:Nat, @CharP (ZMod n) (zAMO n) n := by
  intro n
  refine @CharP.mk (ZMod n) (zAMO n) n ?_
  intro a
  cases n with
  | zero =>
    change Int.ofNat a=Int.ofNat 0 ↔ 0∣a
    refine (⟨congrArg Int.natAbs,congrArg Int.ofNat⟩ : Int.ofNat a=Int.ofNat 0 ↔ a=0).trans ?_
    exact (⟨fun h=> (modZero a).trans (h.trans (modZero 0).symm),fun h=> (modZero a).symm.trans (h.trans (modZero 0))⟩ : a=0 ↔ a%0=0%0).trans (zeroPA 0 a)
  | succ m =>
    let h : CleanNZ m.succ := ⟨fun e=>Nat.noConfusion e⟩
    change @castCF m.succ h a=@castCF m.succ h 0 ↔ m.succ∣a
    exact (⟨congrArg Fin.val,fun e=>@Fin.eq_of_val_eq m.succ (@castCF m.succ h a) (@castCF m.succ h 0) e⟩ : @castCF m.succ h a=@castCF m.succ h 0 ↔ a%m.succ=0%m.succ).trans (zeroPA m.succ a)
end Peanlib.CloudZModCharP
#print axioms Peanlib.CloudZModCharP.zAMO
#print axioms Peanlib.CloudZModCharP.zeroPA
#print axioms Peanlib.CloudZModCharP.charP
