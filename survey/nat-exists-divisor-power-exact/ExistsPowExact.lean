import FiniteExact
import Mathlib.Data.Nat.Factorization.Basic
namespace Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem existsPowIff : ∀ {n k:Nat},n≠0→k≠0→((∃ m:Nat,n∣Nat.pow k m) ↔ ∀ {p:Nat},p∈(cleanPrimeFactorsList n).dedup→p∈(cleanPrimeFactorsList k).dedup) := by
  intro n k hn hk; constructor
  · intro ex p hp
    obtain ⟨m,h⟩:=ex
    let : Decidable (p∈(cleanPrimeFactorsList k).dedup) := factorsMemDec _ _
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro total rest
    apply rest
    intro unique rest
    apply rest
    intro next sorted
    have hm := (factorDedupMem p _).mp hp
    have dp := factorMemberDvdValue app product member hm
    have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime hm
    have dk := factorPowPrimeDvd app product member base evenLaw advance terminal leastPrime occurs p k pp hk m (primeSetDvdTrans dp h)
    exact bad ((factorDedupMem p _).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hk pp dk))
  · intro h
    exact ⟨n,(digits_exact_iff hn hk).mpr h⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.existsPowIff
