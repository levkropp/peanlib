import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem add_le_add_iff_left : type_of% @ENat.add_le_add_iff_left := by
  intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro _ <;> exact WithBot.LE.bot_le _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLE (k+n) (k+m)).trans ((Replay.arithmetic n m k).trans (castLE n m).symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.add_le_add_iff_left
