import StrongDvd
namespace Peanlib.StrongDvdIdentity
open Peanlib.Compare Peanlib.StrongDvdSequencePA
theorem exact : Nat.IsStrongDvdSequence (id : Nat → Nat) := by
  intro a b
  apply Decidable.byContradiction
  intro deny
  apply laws
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ uniqueness
  exact deny (uniqueness a b (Nat.gcd (id a) (id b)) (id (Nat.gcd a b))
    ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl))
end Peanlib.StrongDvdIdentity
#print axioms Peanlib.StrongDvdIdentity.exact
