import KummerValExact
namespace Peanlib.BertrandExact
-- Deliberately import only the earlier namespace-isolated KummerVal proof
-- and computational view. No generic Replay module from the digits lane.
open KummerVal.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev cleanPrime := KummerVal.MathlibView.prime
abbrev NPr (p:Nat) := nPair (nle 2 p) (∀ d:Nat, nDvd d p → (d=1 → False) → d=p)
abbrev BertrandLaw := ∀ n:Nat, (n=0→False) → nEx (fun p => nPair (NPr p) (nPair (nle n.succ p) (nle p (2*n))))
theorem ofGraph (claim:BertrandLaw) (n:Nat) (hn:n≠0) :
    ∃ p, cleanPrime p ∧ n<p ∧ p≤2*n := by
  have ex : ∃ p, primeNat p ∧ n<p ∧ p≤2*n := by
    apply Stable.take
    intro reject
    apply claim n hn
    intro p hp
    apply hp
    intro hprime hrest
    apply hrest
    intro hlt hle
    exact reject ⟨p,(nPrimeIff _).mp hprime,(nltIff _ _).mp hlt,(nleIff _ _).mp hle⟩
  obtain ⟨p,hp,hlt,hle⟩ := ex
  exact ⟨p,(KummerVal.MathlibView.primeIff _).mp hp,hlt,hle⟩
end Peanlib.BertrandExact
#print axioms Peanlib.BertrandExact.ofGraph
