namespace Peanlib.FastFibView
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def fastStep (b : Bool) (p : Nat × Nat) : Nat × Nat :=
  if b then (Nat.pow p.2 2 + Nat.pow p.1 2, p.2 * (2 * p.1 + p.2))
  else (p.1 * (2 * p.2 - p.1), Nat.pow p.2 2 + Nat.pow p.1 2)

def cleanFastStep (n : Nat) (rec : ∀ q : Nat, InvImage (fun x y : Nat => x<y) bitMeasure q n → Nat × Nat) : Nat × Nat :=
  if h : n=0 then (0,1) else fastStep (cleanBodd n) (rec (n>>>1) (bitMeasureDecrease n h))

def cleanFastAux (n : Nat) : Nat × Nat := WellFounded.Nat.fix bitMeasure cleanFastStep n

def cleanFastFib (n : Nat) : Nat := (cleanFastAux n).1
end Peanlib.FastFibView
#print axioms Peanlib.FastFibView.cleanFastAux
#print axioms Peanlib.FastFibView.cleanFastFib
