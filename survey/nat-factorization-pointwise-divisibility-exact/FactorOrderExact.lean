import Replay
import ListSubpermCount
import FactorSublistExact
import FactorSubpermExact
import FactorCountExact
import Mathlib.Data.Nat.Factorization.Defs
namespace Peanlib.NatFactorOrderExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev fl (n:Nat) := FactorCountPA.ScopeListSum.cleanPrimeFactorsList n
abbrev sf (n p:Nat) := FactorCountPA.FactorizationView.scalarFactor n p
theorem countEq (n p:Nat) : (fl n).count p=sf n p := FactorCountPA.ScopeListSum.digits_exact_count_eq
theorem factorOrder : ∀ {d n:Nat}, d≠0→n≠0→((∀ p:Nat,sf d p≤sf n p)↔d∣n) := by
  intro d n hd hn; constructor
  · intro h
    have H : ∀ p:Nat,(fl d).count p≤(fl n).count p := by
      intro p
      exact (countEq d p).symm ▸ (countEq n p).symm ▸ h p
    have sp : (fl d).Subperm (fl n) := (Peanlib.ListSubpermCount.subpermIff Replay.exportedNegative (fl d) (fl n)).mpr H
    exact FactorSubpermPA.ScopeListSum.digits_exact_dvd_of hd sp
  · intro h p
    have sl : (fl d).Sublist (fl n) := FactorSublistPA.ScopeListSum.digits_exact_dvd h hn
    have sp : (fl d).Subperm (fl n) := ⟨fl d,Peanlib.ListSubpermCount.permRefl _,sl⟩
    have H := (Peanlib.ListSubpermCount.subpermIff Replay.exportedNegative (fl d) (fl n)).mp sp p
    exact (countEq d p) ▸ (countEq n p) ▸ H
end Peanlib.NatFactorOrderExact
#print axioms Peanlib.NatFactorOrderExact.factorOrder
