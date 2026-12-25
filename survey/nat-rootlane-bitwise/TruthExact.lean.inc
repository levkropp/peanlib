namespace Peanlib.BitwiseTruth
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem truthNative (f : Bool→Bool→Bool) (H : f false false=false) (n m k : Nat) :
    cleanTestBit (cleanNatBitwise f n m) k = f (cleanTestBit n k) (cleanTestBit m k) := by
  let z := cleanNatBitwise f n m
  let p := Nat.pow 2 k
  let a := n/p
  let b := m/p
  let q := z/p
  let r := a%2
  let s := b%2
  let t := q%2
  have cert := Replay.exportedNegative (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat n m z (congrArg Bool.toNat H) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f n m)
  have L := cert k p a b q r s t ((nPowerIff Peanlib.Checked.power_total.exportedNegative 2 k p).mpr rfl) ((ndivIff n p a).mpr rfl) ((ndivIff m p b).mpr rfl) ((ndivIff z p q).mpr rfl) ((nmodIff a 2 r).mpr rfl) ((nmodIff b 2 s).mpr rfl) ((nmodIff q 2 t).mpr rfl)
  have hr : (cleanTestBit n k).toNat=r := codeTestBit n k
  have hs : (cleanTestBit m k).toNat=s := codeTestBit m k
  apply (codeEq _ _).mpr
  rw [codeTestBit]
  change t=(f (cleanTestBit n k) (cleanTestBit m k)).toNat
  cases hn : cleanTestBit n k with
  | false =>
    cases hm : cleanTestBit m k with
    | false =>
      apply Decidable.byContradiction; intro bad
      exact L (fun h00 rest => bad (h00 (hr.symm.trans (congrArg Bool.toNat hn)) (hs.symm.trans (congrArg Bool.toNat hm))))
    | true =>
      apply Decidable.byContradiction; intro bad
      exact L (fun h00 rest => rest (fun h01 rest => bad (h01 (hr.symm.trans (congrArg Bool.toNat hn)) (hs.symm.trans (congrArg Bool.toNat hm)))))
  | true =>
    cases hm : cleanTestBit m k with
    | false =>
      apply Decidable.byContradiction; intro bad
      exact L (fun h00 rest => rest (fun h01 rest => rest (fun h10 h11 => bad (h10 (hr.symm.trans (congrArg Bool.toNat hn)) (hs.symm.trans (congrArg Bool.toNat hm))))))
    | true =>
      apply Decidable.byContradiction; intro bad
      exact L (fun h00 rest => rest (fun h01 rest => rest (fun h10 h11 => bad (h11 (hr.symm.trans (congrArg Bool.toNat hn)) (hs.symm.trans (congrArg Bool.toNat hm))))))

theorem exactLor : ∀ m n k : Nat, Peanlib.BitView.cleanTestBit (Peanlib.ScopeListSum.cleanNatBitwise or m n) k = (Peanlib.BitView.cleanTestBit m k || Peanlib.BitView.cleanTestBit n k) := truthNative or rfl

theorem exactLand : ∀ m n k : Nat, Peanlib.BitView.cleanTestBit (Peanlib.ScopeListSum.cleanNatBitwise and m n) k = (Peanlib.BitView.cleanTestBit m k && Peanlib.BitView.cleanTestBit n k) := truthNative and rfl

theorem exactLdiff : ∀ m n k : Nat, Peanlib.BitView.cleanTestBit (Peanlib.ScopeListSum.cleanNatBitwise (fun a b => a && !b) m n) k = (Peanlib.BitView.cleanTestBit m k && !(Peanlib.BitView.cleanTestBit n k)) := truthNative (fun a b => a && !b) rfl
end Peanlib.BitwiseTruth
#print axioms Peanlib.BitwiseTruth.truthNative
#print axioms Peanlib.BitwiseTruth.exactLor
#print axioms Peanlib.BitwiseTruth.exactLand
#print axioms Peanlib.BitwiseTruth.exactLdiff
