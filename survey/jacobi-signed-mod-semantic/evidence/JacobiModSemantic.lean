import SignedModSemantic
import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiModSemantic
open Peanlib.ScopeListSum Peanlib.JacobiNative Peanlib.LegendreGateway Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative Peanlib.JacobiModNative Peanlib.SignedModSemantic Peanlib.JacobiSignedSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawTarget : Prop := ∀ (a:Int)(b:Nat), jacobiSym a b=jacobiSym (a % (Int.ofNat b)) b
def rawEqTarget : Prop := ∀ (a t:Int)(b:Nat), a % (Int.ofNat b)=t % (Int.ofNat b) → jacobiSym a b=jacobiSym t b

theorem modEquivalence : rawTarget ↔ Peanlib.JacobiModNative.codedJacobiTarget := by
  constructor
  · intro raw p a b h
    have er := (congIntIff p a b).mp h
    calc
      _ = jacobiSym a p := rawJacobiCode a p
      _ = jacobiSym (a % (Int.ofNat p)) p := raw a p
      _ = jacobiSym (b % (Int.ofNat p)) p := congrArg (fun k=>jacobiSym k p) er
      _ = jacobiSym b p := (raw b p).symm
      _ = _ := (rawJacobiCode b p).symm
  · intro coded a b
    rw [←rawJacobiCode a b,←rawJacobiCode (a % (Int.ofNat b)) b]
    exact coded b a _ (congRem b a)

theorem modEqEquivalence : rawEqTarget ↔ Peanlib.JacobiModNative.codedJacobiTarget := by
  constructor
  · intro raw p a b h
    rw [rawJacobiCode a p, rawJacobiCode b p]
    exact raw a b p ((congIntIff _ _ _).mp h)
  · intro coded a t p h
    rw [←rawJacobiCode a p,←rawJacobiCode t p]
    exact coded p a t ((congIntIff _ _ _).mpr h)

theorem modRawToCoded : rawTarget → Peanlib.JacobiModNative.codedJacobiTarget := modEquivalence.mp
theorem modCodedToRaw : Peanlib.JacobiModNative.codedJacobiTarget → rawTarget := modEquivalence.mpr
theorem modRawProof : rawTarget := modCodedToRaw Peanlib.JacobiModNative.codedJacobiProof
theorem modEqRawToCoded : rawEqTarget → Peanlib.JacobiModNative.codedJacobiTarget := modEqEquivalence.mp
theorem modEqCodedToRaw : Peanlib.JacobiModNative.codedJacobiTarget → rawEqTarget := modEqEquivalence.mpr
theorem modEqRawProof : rawEqTarget := modEqCodedToRaw Peanlib.JacobiModNative.codedJacobiProof
end Peanlib.JacobiModSemantic
#print axioms Peanlib.JacobiModSemantic.modEquivalence
#print axioms Peanlib.JacobiModSemantic.modEqEquivalence
#print axioms Peanlib.JacobiModSemantic.modRawToCoded
#print axioms Peanlib.JacobiModSemantic.modCodedToRaw
#print axioms Peanlib.JacobiModSemantic.modRawProof
#print axioms Peanlib.JacobiModSemantic.modEqRawToCoded
#print axioms Peanlib.JacobiModSemantic.modEqCodedToRaw
#print axioms Peanlib.JacobiModSemantic.modEqRawProof
