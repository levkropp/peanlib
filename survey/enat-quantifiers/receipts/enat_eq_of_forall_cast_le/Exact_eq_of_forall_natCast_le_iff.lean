import Arithmetic
import SentinelBridge
import QuantifierBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
open Peanlib.ENatQuantifierBridge
theorem eq_of_forall_natCast_le_iff : type_of% @ENat.eq_of_forall_natCast_le_iff := by
  intro m n h
  exact injectCode (Replay.arithmetic (code m) (code n) (fun a => ((codeCastLE a m).symm.trans (h a)).trans (codeCastLE a n)))
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.eq_of_forall_natCast_le_iff
