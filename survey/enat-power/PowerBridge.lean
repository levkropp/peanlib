import Mathlib.Data.ENat.Pow
import SentinelBridge

namespace Peanlib.ENatPowerBridge
open Peanlib.ENatBridge

set_option linter.auxLemma false

def emul (a b : ENat) : ENat :=
  @WithTop.instMulZeroClass.match_1 Nat (fun _ _ => WithTop Nat) a b
    (fun a b => some (Nat.mul a b))
    (fun a => if a = 0 then some 0 else none)
    (fun b => if b = 0 then some 0 else none)
    (fun _ => none)

def npow (a : ENat) (n : Nat) : ENat :=
  @WithTop.instMonoidWithZero.match_1 Nat (fun _ _ => WithTop Nat) a n
    (fun a n => some (Nat.pow a n)) (fun _ => some 1) (fun _ => none)

local instance : DecidableEq ENat := WithTop.decidableEq (α := Nat)

def epow (a b : ENat) : ENat :=
  @ENat.instPow.match_1 (fun _ _ => ENat) a b
   (fun a n => npow a n)
   (fun a => if a = ((0 : Nat) : ENat) then ((0 : Nat) : ENat)
             else if a = ((1 : Nat) : ENat) then ((1 : Nat) : ENat)
             else ⊤)

theorem mulTopZero (a : ENat) : code a = 1 → code (emul a ⊤) = 1 := by
  intro h
  have e : a = ((0 : Nat) : ENat) := injectCode h
  subst a
  rfl

theorem mulTopNonzero (a : ENat) : code a ≠ 1 → code (emul a ⊤) = 0 := by
  intro h
  cases a using ENat.recTopCoe
  · rfl
  case coe a =>
    cases a with
    | zero => exact False.elim (h rfl)
    | succ a => rfl

theorem topMulZero (a : ENat) : code a = 1 → code (emul ⊤ a) = 1 := by
  intro h
  have e : a = ((0 : Nat) : ENat) := injectCode h
  subst a
  rfl

theorem topMulNonzero (a : ENat) : code a ≠ 1 → code (emul ⊤ a) = 0 := by
  intro h
  cases a using ENat.recTopCoe
  · rfl
  case coe a =>
    cases a with
    | zero => exact False.elim (h rfl)
    | succ a => rfl

theorem powTopNonzero (a : ENat) (n : Nat) :
    code a = 0 ∧ n ≠ 0 → code (npow a n) = 0 := by
  intro h
  have e := (topIff a).mp h.1
  subst a
  cases n with
  | zero => exact False.elim (h.2 rfl)
  | succ n => rfl

theorem powFinite (a : ENat) (n : Nat) :
    code a ≠ 0 → code (npow a n) ≠ 0 := by
  intro h
  cases a using ENat.recTopCoe
  · exact False.elim (h rfl)
  · exact Nat.noConfusion

theorem powZero (a : ENat) (n : Nat) : n = 0 → code (npow a n) = 2 := by
  intro h
  subst n
  cases a using ENat.recTopCoe <;> rfl

def zeroOrTop (a : ENat) : ENat :=
  if a = ((0 : Nat) : ENat) then ((0 : Nat) : ENat) else ⊤

theorem zeroSubGraph (n : Nat) :
    (n ≤ 0 → n + (0-n) = 0) ∧ (0 ≤ n → 0-n = 0) := by
  constructor
  · intro h
    have e := Nat.eq_zero_of_le_zero h
    subst n
    rfl
  · intro _
    exact Nat.zero_sub n

end Peanlib.ENatPowerBridge
#print axioms Peanlib.ENatPowerBridge.emul
#print axioms Peanlib.ENatPowerBridge.npow
#print axioms Peanlib.ENatPowerBridge.epow
#print axioms Peanlib.ENatPowerBridge.mulTopZero
#print axioms Peanlib.ENatPowerBridge.mulTopNonzero
#print axioms Peanlib.ENatPowerBridge.topMulZero
#print axioms Peanlib.ENatPowerBridge.topMulNonzero
#print axioms Peanlib.ENatPowerBridge.powTopNonzero
#print axioms Peanlib.ENatPowerBridge.powFinite
#print axioms Peanlib.ENatPowerBridge.powZero


#print axioms Peanlib.ENatPowerBridge.zeroOrTop
#print axioms Peanlib.ENatPowerBridge.zeroSubGraph
