namespace Peanlib.BitwiseRec
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem genericBit : ∀ {f : Bool → Bool → Bool}, f false false=false → ∀ (a : Bool) (m : Nat) (b : Bool) (n : Nat), Peanlib.ScopeListSum.cleanNatBitwise f (Nat.bit a m) (Nat.bit b n) = Nat.bit (f a b) (Peanlib.ScopeListSum.cleanNatBitwise f m n) := by
  intro f H a m b n
  repeat first | rewrite [codeBit]
  let z := cleanNatBitwise f m n
  let w := cleanNatBitwise f (2*m+a.toNat) (2*n+b.toNat)
  exact Replay.exportedNegative (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat m n z w a.toNat b.toNat (f a b).toNat ((nleIff _ _).mpr (codeBound a)) ((nleIff _ _).mpr (codeBound b)) ((nleIff _ _).mpr (codeBound (f a b))) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f m n) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f (2*m+a.toNat) (2*n+b.toNat)) (congrArg Bool.toNat H) (codeTruth f a b)

theorem exactLor : ∀ (a : Bool) (m : Nat) (b : Bool) (n : Nat), Peanlib.ScopeListSum.cleanNatBitwise or (Nat.bit a m) (Nat.bit b n) = Nat.bit (a || b) (Peanlib.ScopeListSum.cleanNatBitwise or m n) := genericBit (f := or) rfl

theorem exactLand : ∀ (a : Bool) (m : Nat) (b : Bool) (n : Nat), Peanlib.ScopeListSum.cleanNatBitwise and (Nat.bit a m) (Nat.bit b n) = Nat.bit (a && b) (Peanlib.ScopeListSum.cleanNatBitwise and m n) := genericBit (f := and) rfl

theorem exactLdiff : ∀ (a : Bool) (m : Nat) (b : Bool) (n : Nat), Peanlib.ScopeListSum.cleanNatBitwise (fun x y => x && !y) (Nat.bit a m) (Nat.bit b n) = Nat.bit (a && !b) (Peanlib.ScopeListSum.cleanNatBitwise (fun x y => x && !y) m n) := genericBit (f := fun x y => x && !y) rfl

theorem exactXor : ∀ (a : Bool) (m : Nat) (b : Bool) (n : Nat), Peanlib.ScopeListSum.cleanNatBitwise Bool.xor (Nat.bit a m) (Nat.bit b n) = Nat.bit (bne a b) (Peanlib.ScopeListSum.cleanNatBitwise Bool.xor m n) := genericBit (f := Bool.xor) rfl
end Peanlib.BitwiseRec
#print axioms Peanlib.BitwiseRec.genericBit
#print axioms Peanlib.BitwiseRec.exactLor
#print axioms Peanlib.BitwiseRec.exactLand
#print axioms Peanlib.BitwiseRec.exactLdiff
#print axioms Peanlib.BitwiseRec.exactXor
