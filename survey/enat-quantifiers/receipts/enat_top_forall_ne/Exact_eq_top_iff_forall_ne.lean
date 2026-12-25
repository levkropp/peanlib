import Arithmetic
import SentinelBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
theorem eq_top_iff_forall_ne : type_of% @ENat.eq_top_iff_forall_ne := by
  intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro h m e
    exact c.mp ((topIff a).mpr h) m (congrArg code e)
  · intro h
    exact (topIff a).mp (c.mpr (fun m e => h m (injectCode e)))
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.eq_top_iff_forall_ne
