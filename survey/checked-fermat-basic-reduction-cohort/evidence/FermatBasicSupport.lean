import LucasSupport
import Mathlib.NumberTheory.FLT.Four
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatBasic
open Peanlib.ENatPow Peanlib.Compare Peanlib.LucasSupport Peanlib.ZModInt
abbrev GF (n : Nat) : Prop := ∀ a b c x y z : Nat,
  a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→x+y=z→False
abbrev NF (n : Nat) : Prop := ∀ a b c : Nat, a≠0→b≠0→c≠0→Nat.pow a n+Nat.pow b n≠Nat.pow c n
abbrev GOdd (n : Nat) : Prop := (∀ k : Nat,n=2*k+1→False)→False
abbrev OddN (n : Nat) : Prop := ∃ k : Nat, n=2*k+1
theorem toNative {n : Nat} (h : GF n) : NF n := by
  intro a b c ha hb hc e
  exact h a b c _ _ _ ha hb hc (powReal a n) (powReal b n) (powReal c n) e
theorem toGraph {n : Nat} (h : NF n) : GF n := by
  intro a b c x y z ha hb hc hx hy hz e
  let xeq := (powGraph a n x).mp hx
  let yeq := (powGraph b n y).mp hy
  let zeq := (powGraph c n z).mp hz
  have E : x+y=Nat.pow a n+Nat.pow b n := (congrArg (·+y) xeq).trans (congrArg (Nat.pow a n+·) yeq)
  exact h a b c ha hb hc (E.symm.trans (e.trans zeq))
theorem oddNative {n : Nat} (h : GOdd n) : OddN n := by
  exact (Peanlib.ENatPowCompare.nOddIff n).mp h
end Peanlib.FermatBasic
#print axioms Peanlib.FermatBasic.toNative
#print axioms Peanlib.FermatBasic.toGraph
#print axioms Peanlib.FermatBasic.oddNative
