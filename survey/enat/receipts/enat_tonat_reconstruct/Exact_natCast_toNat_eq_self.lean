import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_toNat_eq_self : type_of% @ENat.natCast_toNat_eq_self := by
  intro a
  have cert := Replay.arithmetic (code a) (ENat.toNat a) (toNatTopCode a) (toNatFiniteCode a)
  exact ⟨fun h => (finiteIff a).mp (cert.mp (congrArg code h)),
    fun h => injectCode (cert.mpr ((finiteIff a).mpr h))⟩
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_toNat_eq_self
