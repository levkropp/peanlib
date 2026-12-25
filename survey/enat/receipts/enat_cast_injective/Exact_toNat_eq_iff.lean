import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_eq_iff : type_of% @ENat.toNat_eq_iff := by
  intro m n hn
  cases m using ENat.recTopCoe
  · constructor
    · intro h; exact False.elim (hn h.symm)
    · intro h; have e := congrArg code h; exact False.elim (Nat.noConfusion e)
  case coe m =>
    constructor
    · intro h; exact injectCode ((Replay.arithmetic m n).mpr h)
    · intro h; exact (Replay.arithmetic m n).mp (congrArg code h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_eq_iff
