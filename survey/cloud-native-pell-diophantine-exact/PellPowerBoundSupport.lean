import PellPowerDifferenceSupport
namespace PellMatHost.CheckedPellPowerBound
open PellMatHost.CheckedPellRecurrence PellMatHost.Compare PellMatHost.CheckedPellPowerDifference PellMatHost.CheckedQuad.Difference
structure PowerBoundCert : Prop where
 total : ∀ b n,nEx fun z=>nTrace b n z
 bound : ∀ a b n z,nle 1 b → nle 1 n → nle z.succ a → nTrace b n z → nle (z+DNeg b).succ (DPos a b)
theorem boundCF (C:PowerBoundCert) {a b n:Nat} (hb:b≠0) (hn:n≠0) (h:Nat.pow b n<a) : ((Nat.pow b n:Nat):Int) < 2*(a:Int)*b-(b:Int)*b-1 := by
 have hb' : 1≤b := by cases b with | zero => exact False.elim (hb rfl) | succ v => exact Nat.succ_le_succ (Nat.zero_le v)
 have hn' : 1≤n := by cases n with | zero => exact False.elim (hn rfl) | succ v => exact Nat.succ_le_succ (Nat.zero_le v)
 have hlt : Nat.pow b n+DNeg b<DPos a b := (nltIff _ _).mp (C.bound a b n _ ((nleIff _ _).mpr hb') ((nleIff _ _).mpr hn') ((nltIff _ _).mpr h) (realizePow C.total b n))
 change Int.ofNat (Nat.pow b n+1) ≤ 2*(a:Int)*b-(b:Int)*b-1
 rw [← pos (Nat.pow b n+1),divisorValue]
 apply (PellMatHost.CheckedQuad.Difference.le _ _ _ _).mpr
 rw [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 (DNeg b),← Nat.add_assoc]
 exact hlt
end PellMatHost.CheckedPellPowerBound
#print axioms PellMatHost.CheckedPellPowerBound.boundCF
#print axioms Int.lt_of_not_ge
