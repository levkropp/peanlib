import GraphSupport
import Arithmetic
import PNatPrimeSupport
import Mathlib.Data.PNat.Prime
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_0fd550764bdc : ∀ {n : PNat}, n ≠ (⟨1,Nat.succ_pos 0⟩ : PNat) → ∃ p : PNat, Peanlib.PNatCompletePrime.MathlibView.prime p.val ∧ Peanlib.PNatCompletePrime.pdvd p n := by
  intro n h
  have certificate := Replay.arithmetic n.val n.property (fun e => h (Subtype.eq e))
  exact by
    obtain ⟨p,hp,pr,hd⟩ := certificate
    let q : PNat := ⟨p,Nat.lt_trans (Nat.succ_pos 0) pr.1⟩
    exact ⟨q,Peanlib.PNatCompletePrime.boundedPrimeRealize p pr,Peanlib.PNatCompletePrime.fromNDvd hd⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_0fd550764bdc
