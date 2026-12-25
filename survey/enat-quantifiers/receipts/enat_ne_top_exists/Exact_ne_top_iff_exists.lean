import Arithmetic
import SentinelBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
theorem ne_top_iff_exists : type_of% @ENat.ne_top_iff_exists := by
  intro a
  have c := Replay.arithmetic (code a)
  constructor
  · intro hn
    obtain ⟨m,e⟩ := c.mp ((finiteIff a).mpr hn)
    exact ⟨m,injectCode e⟩
  · intro h
    obtain ⟨m,e⟩ := h
    exact (finiteIff a).mp (c.mpr ⟨m,congrArg code e⟩)
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.ne_top_iff_exists
