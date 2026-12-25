import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
theorem exact_a37ee0e94871 : ∀ {a b : Rat}, Peanlib.RatCoreBridge.rle a b → Peanlib.RatOrderBridge.nnle (Peanlib.NNRatLiftSupport.nnTo a) (Peanlib.NNRatLiftSupport.nnTo b) := by
  intro a b h
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos a.num) (Peanlib.RatOrderBridge.ineg a.num) a.den (Peanlib.RatOrderBridge.ipos b.num) (Peanlib.RatOrderBridge.ineg b.num) b.den (Peanlib.RatCoreBridge.denPos a) (Peanlib.RatCoreBridge.denPos b) ((Peanlib.RatOrderBridge.ratLeCross a b).mp h)
  exact by
    change Peanlib.RatCoreBridge.rle (Peanlib.NNRatLiftSupport.rmax a Peanlib.RatCoreBridge.rzero) (Peanlib.NNRatLiftSupport.rmax b Peanlib.RatCoreBridge.rzero)
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i ha
      split
      · rfl
      · rename_i hb
        apply (Peanlib.RatOrderBridge.ratLeCross Peanlib.RatCoreBridge.rzero b).mpr
        simp only [Peanlib.RatOrderBridge.crossLeft,Peanlib.RatOrderBridge.crossRight,Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rint,Peanlib.RatOrderBridge.ipos,Peanlib.RatOrderBridge.ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
        exact certificate.1.2 ((show Peanlib.RatOrderBridge.ipos a.num ≤ Peanlib.RatOrderBridge.ineg a.num from by have k := (Peanlib.RatOrderBridge.ratLeCross a Peanlib.RatCoreBridge.rzero).mp ha; simp only [Peanlib.RatOrderBridge.crossLeft,Peanlib.RatOrderBridge.crossRight,Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rint,Peanlib.RatOrderBridge.ipos,Peanlib.RatOrderBridge.ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at k; exact k)) (fun e => hb ((Peanlib.RatOrderBridge.ratLeCross b Peanlib.RatCoreBridge.rzero).mpr (by simp only [Peanlib.RatOrderBridge.crossLeft,Peanlib.RatOrderBridge.crossRight,Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rint,Peanlib.RatOrderBridge.ipos,Peanlib.RatOrderBridge.ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add]; exact e)))
    · rename_i ha
      split
      · rename_i hb
        exact False.elim (certificate.2.1 (fun e => ha ((Peanlib.RatOrderBridge.ratLeCross a Peanlib.RatCoreBridge.rzero).mpr (by simp only [Peanlib.RatOrderBridge.crossLeft,Peanlib.RatOrderBridge.crossRight,Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rint,Peanlib.RatOrderBridge.ipos,Peanlib.RatOrderBridge.ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add]; exact e))) ((show Peanlib.RatOrderBridge.ipos b.num ≤ Peanlib.RatOrderBridge.ineg b.num from by have k := (Peanlib.RatOrderBridge.ratLeCross b Peanlib.RatCoreBridge.rzero).mp hb; simp only [Peanlib.RatOrderBridge.crossLeft,Peanlib.RatOrderBridge.crossRight,Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rint,Peanlib.RatOrderBridge.ipos,Peanlib.RatOrderBridge.ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at k; exact k)))
      · exact h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a37ee0e94871
