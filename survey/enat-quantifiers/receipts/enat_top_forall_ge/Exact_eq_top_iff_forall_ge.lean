import Arithmetic
import SentinelBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
theorem eq_top_iff_forall_ge : type_of% @ENat.eq_top_iff_forall_ge := by
  intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro h m
    have p := c.mp ((topIff a).mpr h)
    cases a using ENat.recTopCoe
    · exact WithBot.LE.bot_le _
    case coe a => exact (castCodeLE m a).mpr (p m Nat.noConfusion)
  · intro h
    apply (topIff a).mp
    apply c.mpr
    intro m ha
    cases a using ENat.recTopCoe
    · exact False.elim (ha rfl)
    case coe a => exact (castCodeLE m a).mp (h m)
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.eq_top_iff_forall_ge
