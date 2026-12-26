import SiegelFormal
import SiegelAlias
namespace Peanlib.SiegelSemantic
open Peanis Peanlib.SiegelNative Peanlib.SiegelGraph Peanlib.SiegelEquiv Peanlib.SiegelAlias
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536
universe u v
abbrev CodedTarget : Prop := (negative SiegelFormal.fullTarget).denote emptyEnv

theorem codedWhole : CodedTarget := SiegelFormal.exportedNegative

theorem positiveExact : FullTarget = (translate SiegelFormal.fullTarget).denote emptyEnv := rfl

theorem appendCert : AppendLaw := Replay.exported Classical.em

-- Both logical interpretations are of the identical, formally composed PA syntax.
-- Classical reasoning is isolated at this host representation boundary.
theorem negativePositive : CodedTarget ↔ FullTarget := by
  rw [positiveExact]
  exact (negative_iff SiegelFormal.fullTarget emptyEnv).symm.trans (translation_iff Classical.em SiegelFormal.fullTarget emptyEnv)

theorem rawToCoded (h : RawSource.{u,v}) : CodedTarget :=
  negativePositive.mpr (nativeToGraph appendCert (rawToNative h))
theorem codedToRaw (h : CodedTarget) : RawSource.{u,v} :=
  nativeToRaw (graphToNative appendCert (negativePositive.mp h))
theorem fullEquivalence : RawSource.{u,v} ↔ CodedTarget := ⟨rawToCoded,codedToRaw⟩

theorem rawPrimeToCoded (h : RawPrimeSource.{u,v}) : CodedTarget :=
  rawToCoded (primeToRaw h)
theorem codedToRawPrime (h : CodedTarget) : RawPrimeSource.{u,v} :=
  rawToPrime (codedToRaw h)
theorem primeEquivalence : RawPrimeSource.{u,v} ↔ CodedTarget := ⟨rawPrimeToCoded,codedToRawPrime⟩
end Peanlib.SiegelSemantic
#print axioms Peanlib.SiegelSemantic.codedWhole
#print axioms Peanlib.SiegelSemantic.positiveExact
#print axioms Peanlib.SiegelSemantic.fullEquivalence
#print axioms Peanlib.SiegelSemantic.rawToCoded
#print axioms Peanlib.SiegelSemantic.codedToRaw
#print axioms Peanlib.SiegelSemantic.primeEquivalence
#print axioms Peanlib.SiegelSemantic.rawPrimeToCoded
#print axioms Peanlib.SiegelSemantic.codedToRawPrime
