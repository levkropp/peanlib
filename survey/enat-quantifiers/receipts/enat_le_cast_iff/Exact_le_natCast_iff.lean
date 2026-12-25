import Arithmetic
import SentinelBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
theorem le_natCast_iff : type_of% @ENat.le_natCast_iff := by
  intro n k
  have c := Replay.arithmetic (code n) k
  constructor
  · intro h
    have p : code n ≠ 0 ∧ code n ≤ k.succ := by
      cases n using ENat.recTopCoe
      · cases h
      case coe n => exact ⟨Nat.noConfusion,(castCodeLE n k).mp h⟩
    obtain ⟨m,hm,e⟩ := c.mp p
    exact ⟨m,(injectCode (a := (m : ENat)) (b := n) e).symm,hm⟩
  · intro h
    obtain ⟨m,e,hm⟩ := h
    have p := c.mpr ⟨m,hm,congrArg code e.symm⟩
    cases n using ENat.recTopCoe
    · exact False.elim (p.1 rfl)
    case coe n => exact (castCodeLE n k).mpr p.2
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.le_natCast_iff
