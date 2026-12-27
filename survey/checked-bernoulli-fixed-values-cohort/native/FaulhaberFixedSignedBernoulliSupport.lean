import FaulhaberFixedBernoulliSupport
import FaulhaberDoubleSignSupport
namespace Peanlib.FaulhaberFixedSignedBernoulliSupport
open Peanlib.FaulhaberFixedBernoulliSupport Peanlib.FaulhaberDoubleSignSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev FixedSignedCert := NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun SA=>NX fun SB=>NX fun SC=>NX fun SD=>NX fun u0=>NX fun u1=>NX fun u2=>NX fun w0=>NX fun w1=>NX fun w2=>
  NC (Uniform 5 F A B C D) (NC (Swap A B C D 5 SA SB) (NC (Swap C D A B 5 SC SD)
  (NC (Entry SA SB 0 u0) (NC (Entry SA SB 1 u1) (NC (Entry SA SB 2 u2)
  (NC (Entry SC SD 0 w0) (NC (Entry SC SD 1 w1) (NC (Entry SC SD 2 w2)
  (NC (u0=w0+F) (NC (2*u1+F=2*w1) (6*u2=6*w2+F)))))))))))
theorem exactSignedAll (cert:Cert)(all:FixedSignedCert):cleanSignedBern 0=rnat 1 ∧ cleanSignedBern 1=frac (-1) 2 ∧ cleanSignedBern 2=frac 1 6 := by
  apply Decidable.byContradiction; intro no; apply all
  intro F hf; apply hf; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro SA hsa; apply hsa; intro SB hsb; apply hsb; intro SC hsc; apply hsc; intro SD hsd; apply hsd; intro u0 hu0; apply hu0; intro u1 hu1; apply hu1; intro u2 hu2; apply hu2; intro w0 hw0; apply hw0; intro w1 hw1; apply hw1; intro w2 hw2; apply hw2
  intro uniform rest; apply rest; intro sp rest; apply rest; intro sn rest; apply rest; intro eu0 rest; apply rest; intro eu1 rest; apply rest; intro eu2 rest; apply rest; intro ew0 rest; apply rest; intro ew1 rest; apply rest; intro ew2 rest; apply rest; intro e0 rest; apply rest; intro e1 e2
  have hF:0<F:=Eq.mpr (congrArg (fun x=>0<x) (uniformDen uniform)) (facPos _)
  have s0:cleanSignedBern 0=frac (value u0 w0) F := by unfold cleanSignedBern;rw [uniformBase cert uniform 0 (by decide),oneSwap hF (by decide : 0<5) sp sn,←cellValue eu0,←cellValue ew0]
  have s1:cleanSignedBern 1=frac (value u1 w1) F := by unfold cleanSignedBern;rw [uniformBase cert uniform 1 (by decide),oneSwap hF (by decide : 1<5) sp sn,←cellValue eu1,←cellValue ew1]
  have s2:cleanSignedBern 2=frac (value u2 w2) F := by unfold cleanSignedBern;rw [uniformBase cert uniform 2 (by decide),oneSwap hF (by decide : 2<5) sp sn,←cellValue eu2,←cellValue ew2]
  exact no ⟨s0.trans (eqFracOne hF e0),s1.trans (eqFracNeg (by decide) hF e1),s2.trans (eqFracPos (by decide) hF e2)⟩
theorem signedZero (c:Cert)(f:FixedSignedCert):cleanSignedBern 0=rnat 1 := (exactSignedAll c f).1
theorem signedOne (c:Cert)(f:FixedSignedCert):cleanSignedBern 1=frac (-1) 2 := (exactSignedAll c f).2.1
theorem signedTwo (c:Cert)(f:FixedSignedCert):cleanSignedBern 2=frac 1 6 := (exactSignedAll c f).2.2
end Peanlib.FaulhaberFixedSignedBernoulliSupport
#print axioms Peanlib.FaulhaberFixedSignedBernoulliSupport.exactSignedAll
#print axioms Peanlib.FaulhaberFixedSignedBernoulliSupport.signedZero
#print axioms Peanlib.FaulhaberFixedSignedBernoulliSupport.signedOne
#print axioms Peanlib.FaulhaberFixedSignedBernoulliSupport.signedTwo
