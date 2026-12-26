import FinSignedSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.FinIteExtra
open Peanlib.FinSigned
theorem exactSub {n:Nat} (a b:Fin n) :
    (Int.ofNat (a-b).val) = Int.ofNat a.val - Int.ofNat b.val + Int.ofNat (if b ≤ a then 0 else n) := by
  have h := finSubIteCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a b
  cases Nat.decLe b.val a.val with
  | isTrue hba =>
    have H : b ≤ a := hba
    rw [if_pos H] at h ⊢
    exact h.trans (by cases (Int.ofNat a.val - Int.ofNat b.val) <;> rfl)
  | isFalse hba =>
    have H : ¬ b ≤ a := hba
    rw [if_neg H] at h ⊢
    exact h
end Peanlib.FinIteExtra
#print axioms Peanlib.FinIteExtra.exactSub
