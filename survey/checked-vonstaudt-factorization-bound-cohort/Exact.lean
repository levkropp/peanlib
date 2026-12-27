import FactorView
import Mathlib.NumberTheory.Bernoulli
namespace Peanlib.VonStaudtFactorBound
open Peanlib.Compare Peanlib.ValuationView
theorem graph : ∀ p d e:Nat,nPr p → nle 2 d → nScalarFactor (d+1) p e → nle (e+1) d := Replay.exportedNegative
theorem exact {p d:Nat} [hp:Fact (Peanlib.MathlibView.prime p)] (hd:2≤d) : Peanlib.FactorizationView.scalarFactor (d+1) p≤d-1 := by
 let e:=Peanlib.ValuationView.scalarFactor (d+1) p
 have pr:primeNat p := (Peanlib.MathlibView.primeIff p).mpr hp.out
 have hf:nScalarFactor (d+1) p e := (nScalarFactorIff Peanlib.Checked.power_total.exportedNegative _ _ _).mpr rfl
 have h := (nltIff _ _).mp (graph p d e ((nPrimeIff p).mpr pr) ((nleIff 2 d).mpr hd) hf)
 rw [Peanlib.FactorizationView.scalarFactorEq]
 exact Nat.le_sub_one_of_lt h
end Peanlib.VonStaudtFactorBound
#print axioms Peanlib.VonStaudtFactorBound.graph
#print axioms Peanlib.VonStaudtFactorBound.exact
