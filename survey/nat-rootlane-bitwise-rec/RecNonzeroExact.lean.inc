namespace Peanlib.BitwiseRec
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem genericNonzero (f : Bool→Bool→Bool) (a : Bool) (m : Nat) (b : Bool) (n : Nat) (hm : 2*m+a.toNat≠0) (hn : 2*n+b.toNat≠0) :
    cleanNatBitwise f (Nat.bit a m) (Nat.bit b n) = Nat.bit (f a b) (cleanNatBitwise f m n) := by
  repeat first | rewrite [codeBit]
  let z := cleanNatBitwise f m n
  let w := cleanNatBitwise f (2*m+a.toNat) (2*n+b.toNat)
  exact Replay.exportedNegative (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat m n z w a.toNat b.toNat (f a b).toNat ((nleIff _ _).mpr (codeBound a)) ((nleIff _ _).mpr (codeBound b)) ((nleIff _ _).mpr (codeBound (f a b))) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f m n) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f (2*m+a.toNat) (2*n+b.toNat)) hm hn (codeTruth f a b)

theorem bitNonzero (a : Bool) (m : Nat) (H : m=0 → a=true) : 2*m+a.toNat≠0 := by
  intro e
  have hm : m=0 := by
    cases m with
    | zero => rfl
    | succ m => cases a <;> change Nat.succ _=0 at e <;> cases e
  have ha := H hm
  rw [hm,ha] at e
  cases e

theorem exactBitNonzero : ∀ {f : Bool → Bool → Bool} (a : Bool) (m : Nat) (b : Bool) (n : Nat), (m=0 → a=true) → (n=0 → b=true) → Peanlib.ScopeListSum.cleanNatBitwise f (Nat.bit a m) (Nat.bit b n) = Nat.bit (f a b) (Peanlib.ScopeListSum.cleanNatBitwise f m n) := by
  intro f a m b n ham hbn
  exact genericNonzero f a m b n (bitNonzero a m ham) (bitNonzero b n hbn)

theorem cleanBitSplit (n:Nat) : Nat.bit (cleanBodd n) (n/2)=n := by
  rw [codeBit,codeBodd]
  exact Peanlib.Compare.splitNat (Nat.succ_pos 1) n

theorem exactStep : ∀ {f : Bool → Bool → Bool} {n m : Nat}, n≠0 → m≠0 → Peanlib.ScopeListSum.cleanNatBitwise f n m = Nat.bit (f (Peanlib.BitView.cleanBodd n) (Peanlib.BitView.cleanBodd m)) (Peanlib.ScopeListSum.cleanNatBitwise f (n/2) (m/2)) := by
  intro f n m hn hm
  have en : 2*(n/2)+(cleanBodd n).toNat=n := by rw [codeBodd];exact Peanlib.Compare.splitNat (Nat.succ_pos 1) n
  have em : 2*(m/2)+(cleanBodd m).toNat=m := by rw [codeBodd];exact Peanlib.Compare.splitNat (Nat.succ_pos 1) m
  have pn : 2*(n/2)+(cleanBodd n).toNat≠0 := fun e => hn (en.symm.trans e)
  have pm : 2*(m/2)+(cleanBodd m).toNat≠0 := fun e => hm (em.symm.trans e)
  have E := genericNonzero f (cleanBodd n) (n/2) (cleanBodd m) (m/2) pn pm
  rw [cleanBitSplit n,cleanBitSplit m] at E
  exact E
end Peanlib.BitwiseRec
#print axioms Peanlib.BitwiseRec.genericNonzero
#print axioms Peanlib.BitwiseRec.exactBitNonzero
#print axioms Peanlib.BitwiseRec.exactStep
