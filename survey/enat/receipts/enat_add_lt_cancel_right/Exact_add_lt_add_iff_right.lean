import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem add_lt_add_iff_right : type_of% @ENat.add_lt_add_iff_right := by
  intro m n k hk
  cases k using ENat.recTopCoe
  · exact False.elim (hk rfl)
  case coe k =>
    cases m using ENat.recTopCoe <;> cases n using ENat.recTopCoe
    · constructor <;> intro h <;> cases h
    · constructor <;> intro _ <;> exact WithBot.LT.bot_lt _
    · constructor <;> intro h <;> cases h
    · rename_i m n
      exact (castLT (n+k) (m+k)).trans ((Replay.arithmetic n m k).trans (castLT n m).symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.add_lt_add_iff_right
