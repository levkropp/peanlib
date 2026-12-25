import Arithmetic
import SentinelBridge
namespace Peanlib.ENatQuantifierExact
open Peanlib.ENatBridge
theorem exists_nat_gt : type_of% @ENat.exists_nat_gt := by
  intro a hn
  obtain ⟨m,bound,h⟩ := Replay.arithmetic (code a) ((finiteIff a).mpr hn)
  refine ⟨m,?_⟩
  cases a using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe v => exact (castCodeLT v m).mpr h
end Peanlib.ENatQuantifierExact
#print axioms Peanlib.ENatQuantifierExact.exists_nat_gt
