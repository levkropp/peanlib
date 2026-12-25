import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import RatPowerSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_40d3ad1bf97f : ∀ (num : Int) (den : Nat) (hd : den≠0) (hr : Nat.Coprime num.natAbs den) (n : Nat), (Peanlib.RatPowerSupport.rpow Replay.exportedNegative (⟨num,den,hd,hr⟩ : Rat) n)=(Peanlib.RatPowerSupport.rpow Replay.exportedNegative (⟨num,den,hd,hr⟩ : Rat) n) := by
  intro num den hd hr n
  have certificate := Replay.exportedNegative 
  exact (Peanlib.RatPowerSupport.powNorm certificate (⟨num,den,hd,hr⟩ : Rat) n).trans (Peanlib.RatSignedNormalizeBridge.normSignedCoprime _ _ (Peanlib.RatPowerSupport.rpow certificate (⟨num,den,hd,hr⟩ : Rat) n).den_nz (Peanlib.RatPowerSupport.rpow certificate (⟨num,den,hd,hr⟩ : Rat) n).reduced)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_40d3ad1bf97f
