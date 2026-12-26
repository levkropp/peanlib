import ExactBinaryDigits
import Mathlib.Data.Nat.Bitwise
namespace Peanlib.BitGetIExact
open Peanlib.BinaryDigitsExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem shiftInside (n i:Nat) : n >>> (i+1) = (n>>>1) >>> i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change (n >>> (i+1))/2=((n>>>1)>>>i)/2
    exact congrArg (fun x:Nat=>x/2) ih

theorem testShift (n i:Nat) : BitOddPA.BitView.cleanTestBit n (i+1)=
    BitOddPA.BitView.cleanTestBit (n>>>1) i :=
  congrArg (fun q:Nat=>BitOddPA.ScopeListSum.cleanLand 1 q != 0) (shiftInside n i)

theorem zeroBits : cleanBits 0=[] := rfl

theorem bitTail (n:Nat) : cleanBits (n>>>1)=(cleanBits n).tail := by
  by_cases h:n=0
  · subst n;rfl
  · rw [bitsStepEq n h];rfl

set_option genInjectivity false in
def cleanGet? : List Bool → Nat → Option Bool
  | a::_,0=>some a
  | _::as,n+1=>cleanGet? as n
  | [],_=>none

def cleanGetI (l:List Bool) (i:Nat) : Bool := (cleanGet? l i).getD false

theorem bitHead (n:Nat) : BitOddPA.BitView.cleanBodd n=cleanGetI (cleanBits n) 0 := by
  by_cases h:n=0
  · subst n;rfl
  · rw [bitsStepEq n h];rfl

theorem getTail (l:List Bool) (i:Nat) : cleanGetI l.tail i=cleanGetI l (i+1) := by cases l <;> rfl

theorem testBit_eq_inth (n i:Nat) : BitOddPA.BitView.cleanTestBit n i=cleanGetI (cleanBits n) i := by
  induction i generalizing n with
  | zero=>exact bitHead n
  | succ i ih=>
    exact (testShift n i).trans ((ih (n>>>1)).trans ((congrArg (fun l:List Bool=>cleanGetI l i) (bitTail n)).trans (getTail _ i)))
end Peanlib.BitGetIExact
#print axioms Peanlib.BitGetIExact.testBit_eq_inth
