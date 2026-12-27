import Mathlib.Data.ENat.Basic
namespace Peanlib.ENatBridge

def code : ENat → Nat
  | none => 0
  | some n => Nat.succ n

def decode : Nat → ENat
  | 0 => none
  | n+1 => some n

theorem decode_code (a : ENat) : decode (code a) = a := by
  cases a using ENat.recTopCoe <;> rfl

theorem code_decode (n : Nat) : code (decode n) = n := by cases n <;> rfl

theorem injectCode {a b : ENat} (h : code a = code b) : a = b :=
  (decode_code a).symm.trans ((congrArg decode h).trans (decode_code b))

theorem topCode : code (⊤ : ENat) = 0 := rfl
theorem castCode (n : Nat) : code (n : ENat) = n.succ := rfl

theorem topIff (a : ENat) : code a = 0 ↔ a = ⊤ :=
  ⟨fun h => injectCode h, fun h => congrArg code h⟩

theorem finiteIff (a : ENat) : code a ≠ 0 ↔ a ≠ ⊤ :=
  ⟨fun h e => h ((topIff a).mpr e), fun h e => h ((topIff a).mp e)⟩

theorem finiteLt (a : ENat) : code a ≠ 0 ↔ a < ⊤ := by
  cases a using ENat.recTopCoe
  · constructor
    · intro h; exact False.elim (h rfl)
    · intro h; cases h
  · constructor
    · intro _; exact WithBot.LT.bot_lt _
    · intro _; exact Nat.noConfusion

theorem castLE (a b : Nat) : ((a : ENat) ≤ b) ↔ a ≤ b := by
  constructor
  · intro h; cases h with | coe_le_coe h => exact h
  · intro h; change WithBot.LE (α := OrderDual Nat) (some b) (some a); exact .coe_le_coe h
theorem castLT (a b : Nat) : ((a : ENat) < b) ↔ a < b := by
  constructor
  · intro h; cases h with | coe_lt_coe h => exact h
  · intro h; change WithBot.LT (α := OrderDual Nat) (some b) (some a); exact .coe_lt_coe h

theorem addZeroCode (a b : ENat) :
    (code a = 0 → code (a+b) = 0) := by
  intro e
  have h : a = ⊤ := (topIff a).mp e
  subst a
  cases b using ENat.recTopCoe <;> rfl

theorem addZeroCodeR (a b : ENat) :
    (code b = 0 → code (a+b) = 0) := by
  intro e
  have h : b = ⊤ := (topIff b).mp e
  subst b
  cases a using ENat.recTopCoe <;> rfl

theorem addFiniteCode (a b : ENat) :
    code a ≠ 0 ∧ code b ≠ 0 → code (a+b) ≠ 0 := by
  intro h
  cases a using ENat.recTopCoe
  · exact False.elim (h.1 rfl)
  case coe a =>
    cases b using ENat.recTopCoe
    · exact False.elim (h.2 rfl)
    case coe b => exact Nat.noConfusion

theorem castCodeLE (a b : Nat) :
    ((a : ENat) ≤ b) ↔ code (a : ENat) ≤ code (b : ENat) :=
  ⟨fun h => Nat.succ_le_succ ((castLE a b).mp h),
   fun h => (castLE a b).mpr (Nat.le_of_succ_le_succ h)⟩

theorem castCodeLT (a b : Nat) :
    ((a : ENat) < b) ↔ code (a : ENat) < code (b : ENat) :=
  ⟨fun h => Nat.succ_lt_succ ((castLT a b).mp h),
   fun h => (castLT a b).mpr (Nat.lt_of_succ_lt_succ h)⟩

theorem toNatTopCode (a : ENat) : code a = 0 → ENat.toNat a = 0 := by
  intro h
  have e := (topIff a).mp h
  subst a
  rfl

theorem toNatFiniteCode (a : ENat) : code a ≠ 0 → code a = (ENat.toNat a).succ := by
  intro h
  cases a using ENat.recTopCoe
  · exact False.elim (h rfl)
  · rfl


end Peanlib.ENatBridge
#print axioms Peanlib.ENatBridge.decode_code
#print axioms Peanlib.ENatBridge.code_decode
#print axioms Peanlib.ENatBridge.injectCode
#print axioms Peanlib.ENatBridge.finiteLt
#print axioms Peanlib.ENatBridge.castLE
#print axioms Peanlib.ENatBridge.castLT
#print axioms Peanlib.ENatBridge.addZeroCode
#print axioms Peanlib.ENatBridge.addZeroCodeR
#print axioms Peanlib.ENatBridge.addFiniteCode

