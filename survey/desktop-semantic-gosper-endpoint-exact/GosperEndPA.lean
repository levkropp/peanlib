import Replay
namespace Peanlib.GosperEndExact
abbrev EndLawAll := ∀ n c : Nat, ((n+1)*c+(n+1)*c)*(n+2)=(2*(n+1)*(n+2))*c
theorem endLawAll : EndLawAll := by
  intro n c
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro total rest
  apply rest
  intro law endLaw
  exact bad (endLaw n c)
#print axioms endLawAll
end Peanlib.GosperEndExact
