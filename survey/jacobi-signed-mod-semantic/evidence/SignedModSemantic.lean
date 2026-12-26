import JacobiModNative
import Mathlib.Data.Int.ModEq
namespace Peanlib.SignedModSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LegendreSignedNative Peanlib.JacobiModNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
theorem recoverSigned (a:Int) : (Int.ofNat (LegendreSignedNative.posPart a)) - (Int.ofNat (LegendreSignedNative.negPart a)) = a := by
  cases a with
  | ofNat n => change Int.ofNat n - (0:Int)=Int.ofNat n; exact Int.sub_zero _
  | negSucc n => rfl

theorem congIntIff (p:Nat) (a b:Int) : CongInt p a b ↔ a % (Int.ofNat p) = b % (Int.ofNat p) := by
  refine (nModEqIff p _ _).trans ?_
  change Nat.ModEq p (LegendreSignedNative.posPart a+LegendreSignedNative.negPart b) (LegendreSignedNative.posPart b+LegendreSignedNative.negPart a) ↔ Int.ModEq (Int.ofNat p) a b
  rw [Nat.modEq_iff_dvd,Int.modEq_iff_dvd,Int.natCast_add,Int.natCast_add]
  have ha:=recoverSigned a
  have hb:=recoverSigned b
  have eq : (Int.ofNat (LegendreSignedNative.posPart b) + Int.ofNat (LegendreSignedNative.negPart a)) - (Int.ofNat (LegendreSignedNative.posPart a) + Int.ofNat (LegendreSignedNative.negPart b)) = b-a := by omega
  change Int.ofNat p ∣ (Int.ofNat (LegendreSignedNative.posPart b) + Int.ofNat (LegendreSignedNative.negPart a)) - (Int.ofNat (LegendreSignedNative.posPart a) + Int.ofNat (LegendreSignedNative.negPart b)) ↔ Int.ofNat p ∣ b-a
  rw [eq]

theorem congRem (p:Nat) (a:Int) : CongInt p a (a % (Int.ofNat p)) :=
  (congIntIff p _ _).mpr (Int.emod_emod _ _).symm
end Peanlib.SignedModSemantic
#print axioms Peanlib.SignedModSemantic.recoverSigned
#print axioms Peanlib.SignedModSemantic.congIntIff
#print axioms Peanlib.SignedModSemantic.congRem
