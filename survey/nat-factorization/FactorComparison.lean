import PrimeDecision
namespace Peanlib.ValuationView
open Peanlib.Compare
abbrev nPr (p:Nat) := nPair (nle 2 p) (∀ d : Nat, nDvd d p → (d=1 → False) → d=p)
abbrev nScalarFactor (n p e : Nat) := nPair (nPr p → nVal p n e) ((nPr p → False) → e=0)

theorem nScalarFactorIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p e : Nat) :
    nScalarFactor n p e ↔ e = scalarFactor n p := by
  have interpretation : nScalarFactor n p e ↔ ((primeNat p → e = padicValNat p n) ∧ ((primeNat p → False) → e = 0)) := nAndIff (imp_congr (nPrimeIff p) (nValIff total p n e))
    (imp_congr (imp_congr (nPrimeIff p) Iff.rfl) Iff.rfl)
  constructor
  · intro h
    have h' := interpretation.mp h
    cases primeDecision p with
    | isTrue hp => unfold scalarFactor; rw [if_pos hp]; exact h'.1 hp
    | isFalse hp => unfold scalarFactor; rw [if_neg hp]; exact h'.2 hp
  · intro h
    apply interpretation.mpr
    constructor
    · intro hp; unfold scalarFactor at h; rw [if_pos hp] at h; exact h
    · intro hp; unfold scalarFactor at h; rw [if_neg hp] at h; exact h
end Peanlib.ValuationView
#print axioms Peanlib.ValuationView.nScalarFactorIff
