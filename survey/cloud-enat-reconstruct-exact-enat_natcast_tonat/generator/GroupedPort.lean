import Arithmetic
import SentinelBridge
import Mathlib.Data.ENat.Basic
namespace Peanlib.CloudENatReconstructAlias
open Peanlib.ENatBridge
set_option linter.deprecated false
theorem reconstruct : ∀ {a : ENat}, a ≠ ⊤ → (ENat.toNat a : ENat) = a := by
  intro a h
  have cert := Replay.arithmetic (code a) (ENat.toNat a) (toNatTopCode a) (toNatFiniteCode a)
  exact injectCode (cert.mpr ((finiteIff a).mpr h))
theorem reconstructOld : ∀ {a : ENat}, a ≠ ⊤ → (ENat.toNat a : ENat) = a := reconstruct
end Peanlib.CloudENatReconstructAlias
#print axioms Peanlib.CloudENatReconstructAlias.reconstruct

#print axioms Peanlib.CloudENatReconstructAlias.reconstructOld
