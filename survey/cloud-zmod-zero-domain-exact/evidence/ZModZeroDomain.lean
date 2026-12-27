import Host
import Mathlib.Data.ZMod.Basic
namespace Peanlib.CloudZModZeroDomain
-- At modulus zero the actual native ZMod carrier and semiring operations are those of Int.
-- The domain proof is not the source instance: consume the independent signed PA cancellation proof.
theorem exactZModZeroDomain : @IsDomain (ZMod 0) Peanlib.CleanIntRing.semiring :=
  Peanlib.CloudIntRingBundle.exactDomain
#print axioms exactZModZeroDomain
end Peanlib.CloudZModZeroDomain
