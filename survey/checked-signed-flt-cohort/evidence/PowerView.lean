import FactorView
import Mathlib.NumberTheory.FermatPsp
namespace Peanlib.FermatPowerView
open Peanlib.Compare Peanlib.ScopeListSum
abbrev PowPA (a n z:Nat) := NEx fun r=>NEx fun b=>NPair (Cell r b 0 1) (NPair (∀ i x, NLt i n→Cell r b i x→Cell r b (i+1) (x*a)) (Cell r b n z))
theorem powerWitness (app:AppendLaw) (a n:Nat) : PowPA a n (Nat.pow a n) := by
  intro no; apply tableExists app (Nat.pow a) (n+1)
  intro r ax; apply ax; intro b tf
  apply no r; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
end Peanlib.FermatPowerView
#print axioms Peanlib.FermatPowerView.powerWitness
