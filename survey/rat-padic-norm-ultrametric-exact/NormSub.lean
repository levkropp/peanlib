import NormAdd
import NNRatAdditionSupport
namespace Peanlib.PadicNormAdd
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact Peanlib.PadicNormProduct
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
theorem addCertCF : Peanlib.RatAdditionBridge.AddCert := by with_unfolding_all exact NormAddPA.RatValuation.addCert
abbrev sub := Peanlib.RatAdditionBridge.rsub addCertCF

theorem addSame (a b:Rat):add a b=Peanlib.RatAdditionBridge.radd addCertCF a b := by with_unfolding_all rfl

theorem exactSubNative : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {q r:Rat},rle (norm p (sub q r)) (maxR (norm p q) (norm p r)) := by
  intro p hp q r
  have e : sub q r=add q (rneg r) := (Peanlib.RatAdditionBridge.subEqAddNeg addCertCF q r).trans (addSame q (rneg r)).symm
  rw [e]
  exact exactSub
#print axioms addCertCF
#print axioms addSame
#print axioms exactSubNative
end Peanlib.PadicNormAdd

