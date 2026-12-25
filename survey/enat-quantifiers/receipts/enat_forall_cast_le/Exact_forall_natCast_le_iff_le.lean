import Arithmetic
import SentinelBridge
import QuantifierBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
open Peanlib.ENatQuantifierBridge
theorem forall_natCast_le_iff_le : type_of% @ENat.forall_natCast_le_iff_le := by
  intro m n
  have c := Replay.arithmetic (code m) (code n)
  constructor
  · intro h
    exact (codeLE m n).mpr (c.mp (fun a ha => (codeCastLE a n).mp (h a ((codeCastLE a m).mpr ha))))
  · intro h a ha
    exact (codeCastLE a n).mpr (c.mpr ((codeLE m n).mp h) a ((codeCastLE a m).mp ha))
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.forall_natCast_le_iff_le
