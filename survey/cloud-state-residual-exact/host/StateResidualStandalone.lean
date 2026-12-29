import StateRefinementStandalone

namespace Peanlib.StateResidual
open StateTransition Relation Peanlib.FiniteStateTrajectoryDraft Peanlib.FiniteStateRefinement
universe u v

-- The positive path on the second state is concatenated with the
-- supplied single transition using the previously checked PA run addition.
theorem reaches0Single {σ : Type u} {f : σ → Option σ} {a b : σ}
    (h : b ∈ f a) : Reaches₀ f a b := by
  intro d hd
  exact joinPos (witnessReachPos (n:=0) h) hd

theorem reaches0Head {σ : Type u} {f : σ → Option σ} {a b c : σ}
    (h : b ∈ f a) (h₂ : Reaches₀ f b c) : Reaches₀ f a c :=
  fun d hd => reaches0Single h d (h₂ d hd)

theorem reaches0Tail {σ : Type u} {f : σ → Option σ} {a b c : σ}
    (h₁ : Reaches₀ f a b) (h : c ∈ f b) : Reaches₀ f a c :=
  fun d hd => h₁ d (reaches0Single h d hd)

-- The positive-reach branch uses the actual finite path witness and
-- equality of the very first state transition; the terminal branch
-- evaluates the original FRespects definition without extra hypotheses.
theorem fRespectsEq {σ₁ : Type u} {σ₂ : Type v}
    {f₂ : σ₂ → Option σ₂} {tr : σ₁ → σ₂} {a₂ b₂ : σ₂}
    (h : f₂ a₂ = f₂ b₂) : ∀ {b₁}, FRespects f₂ tr a₂ b₁ ↔ FRespects f₂ tr b₂ b₁ := by
  intro b₁
  cases b₁ with
  | none => change (f₂ a₂ = none) ↔ (f₂ b₂ = none); rw [h]
  | some c => exact reachesEqFirst h

end Peanlib.StateResidual
