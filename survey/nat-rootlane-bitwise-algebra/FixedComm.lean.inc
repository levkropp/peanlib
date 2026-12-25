namespace Peanlib.BitwiseFixedComm
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem commNative (f : Bool→Bool→Bool) (H : f false true=f true false) (n m : Nat) : cleanNatBitwise f n m=cleanNatBitwise f m n :=
  Replay.exportedNegative (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat n m (cleanNatBitwise f n m) (cleanNatBitwise f m n) (congrArg Bool.toNat H) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f n m) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f m n)

theorem exactLor : ∀ n m : Nat, Peanlib.ScopeListSum.cleanNatBitwise or n m = Peanlib.ScopeListSum.cleanNatBitwise or m n := commNative or rfl

theorem exactLand : ∀ n m : Nat, Peanlib.ScopeListSum.cleanNatBitwise and n m = Peanlib.ScopeListSum.cleanNatBitwise and m n := commNative and rfl
end Peanlib.BitwiseFixedComm
#print axioms Peanlib.BitwiseFixedComm.commNative
#print axioms Peanlib.BitwiseFixedComm.exactLor
#print axioms Peanlib.BitwiseFixedComm.exactLand
