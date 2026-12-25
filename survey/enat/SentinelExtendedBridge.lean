import SentinelBridge

namespace Peanlib.ENatExtendedBridge
open Peanlib.ENatBridge

theorem subTopResult (a b : ENat) :
    code a = 0 ∧ code b ≠ 0 → code (a-b) = 0 := by
  intro h
  have h' : a = ⊤ := (topIff a).mp h.1
  subst a
  cases b using ENat.recTopCoe
  · exact False.elim (h.2 rfl)
  · rfl

theorem subFiniteResult (a b : ENat) :
    code a ≠ 0 → code (a-b) ≠ 0 := by
  intro h
  cases a using ENat.recTopCoe
  · exact False.elim (h rfl)
  case coe a =>
    cases b using ENat.recTopCoe <;> exact Nat.noConfusion

theorem subRightTopResult (a b : ENat) :
    code b = 0 → code (a-b) ≠ 0 := by
  intro h
  have h' : b = ⊤ := (topIff b).mp h
  subst b
  cases a using ENat.recTopCoe <;> exact Nat.noConfusion

end Peanlib.ENatExtendedBridge
#print axioms Peanlib.ENatExtendedBridge.subTopResult
#print axioms Peanlib.ENatExtendedBridge.subFiniteResult
#print axioms Peanlib.ENatExtendedBridge.subRightTopResult
#print axioms Peanlib.ENatBridge.castCodeLE
#print axioms Peanlib.ENatBridge.castCodeLT
#print axioms Peanlib.ENatBridge.toNatTopCode
#print axioms Peanlib.ENatBridge.toNatFiniteCode
#print axioms Peanlib.ENatBridge.topIff
#print axioms Peanlib.ENatBridge.finiteIff
#print axioms Peanlib.ENatBridge.castCode
#print axioms Peanlib.ENatBridge.topCode

