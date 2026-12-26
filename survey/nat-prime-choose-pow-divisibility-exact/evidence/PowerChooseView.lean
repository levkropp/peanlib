import ChooseView
import Mathlib.Data.Nat.Multiplicity
namespace Peanlib.PowerChooseView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView
abbrev PowPA (p n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (∀ i x, NLt i n→Cell a b i x→Cell a b (i+1) (x*p)) (Cell a b n z))
abbrev Law := ∀ p r n k x:Nat, PrimePA p→PowPA p r n→ChoosePA n k x→NPair (DvdGraphPA p x→NPair (¬k=0) (¬k=n)) (NPair (¬k=0) (¬k=n)→DvdGraphPA p x)
abbrev Bundle := NPair AppendLaw Law
theorem powWitness (app:AppendLaw) (p n:Nat) : PowPA p n (Nat.pow p n) := by
  intro no; apply tableExists app (Nat.pow p) (n+1)
  intro a ax; apply ax; intro b tf
  apply no a; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
end Peanlib.PowerChooseView
#print axioms Peanlib.PowerChooseView.powWitness
