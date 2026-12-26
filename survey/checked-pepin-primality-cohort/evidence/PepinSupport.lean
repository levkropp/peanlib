import LucasSupport
import ZModRepresentSupport
import Mathlib.NumberTheory.Fermat
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.PepinExact
open Peanlib.LucasSupport Peanlib.ENatPow Peanlib.Compare Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.CyclicSupport
abbrev P := PowG
abbrev F (n : Nat) := (Nat.pow 2 (Nat.pow 2 n)).succ
abbrev half (n : Nat) := Nat.pow 2 (Nat.pow 2 n-1)
abbrev NSub (a b c : Nat) : Prop := ((nle b a→b+c=a)→(nle a b→c=0)→False)→False
theorem modNeg (N k : Nat) (h : zpow N.succ k (zcast N.succ 3) = zneg N.succ (zone N.succ)) :
    M N.succ (Nat.pow 3 k) N := by
  have h1 := (zcastPowCF splitCert N.succ 3 k).symm.trans h
  have h2 : (Nat.pow 3 k)%N.succ=N :=
    (castVal _ _).symm.trans ((congrArg ZMod.val h1).trans (zmodValNegOneCF splitCert N))
  exact (nModEqIff _ _ _).mpr (h2.trans (smallModPACF splitCert _ _ (Nat.lt_succ_self N)).symm)
end Peanlib.PepinExact
#print axioms Peanlib.PepinExact.modNeg
