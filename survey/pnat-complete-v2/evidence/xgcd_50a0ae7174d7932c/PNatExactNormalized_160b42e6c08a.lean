import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_160b42e6c08a : ∀ (u : PNat.XgcdType), u.wp+u.zp+u.wp*u.zp=u.x*u.y ↔ (⟨(u.wp+1)*(u.zp+1),Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩ : PNat)=Nat.succPNat (u.x*u.y) := by
  intro u
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp
  exact Iff.intro (fun h => Subtype.eq (certificate.mp h)) (fun h => certificate.mpr (congrArg Subtype.val h))
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_160b42e6c08a
