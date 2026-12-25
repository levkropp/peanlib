import SentinelBridge
namespace Peanlib.ENatQuantifierBridge
open Peanlib.ENatBridge

def lowerBound (a : ENat) (m : Nat) : Prop :=
  code a ≠ 0 → Nat.succ m ≤ code a

def encodedLE (a b : ENat) : Prop :=
  code b ≠ 0 → code a ≠ 0 ∧ code a ≤ code b

theorem codeCastLE (m : Nat) (a : ENat) : ((m : ENat) ≤ a) ↔ lowerBound a m := by
  cases a using ENat.recTopCoe
  · exact ⟨fun _ h => False.elim (h rfl), fun _ => WithBot.LE.bot_le _⟩
  case coe a =>
    exact ⟨fun h _ => (castCodeLE m a).mp h, fun h => (castCodeLE m a).mpr (h Nat.noConfusion)⟩

theorem codeLE (a b : ENat) : (a ≤ b) ↔ encodedLE a b := by
  cases b using ENat.recTopCoe
  · exact ⟨fun _ h => False.elim (h rfl), fun _ => WithBot.LE.bot_le _⟩
  case coe b =>
    cases a using ENat.recTopCoe
    · constructor
      · intro h; cases h
      · intro h
        exact False.elim ((h Nat.noConfusion).1 rfl)
    case coe a =>
      exact ⟨fun h _ => ⟨Nat.noConfusion,(castCodeLE a b).mp h⟩,
        fun h => (castCodeLE a b).mpr (h Nat.noConfusion).2⟩
end Peanlib.ENatQuantifierBridge
#print axioms Peanlib.ENatQuantifierBridge.lowerBound
#print axioms Peanlib.ENatQuantifierBridge.encodedLE
#print axioms Peanlib.ENatQuantifierBridge.codeCastLE
#print axioms Peanlib.ENatQuantifierBridge.codeLE

