import GraphBridge
import StrongDvdReplay
import Mathlib.Data.Nat.DvdSequence
import Lean.Elab.Command
namespace Peanlib.StrongDvdSequencePA
open Peanlib.Compare
set_option maxHeartbeats 64000000
abbrev G (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d:Nat,nDvd d a → nDvd d b → nDvd d g))
abbrev A := ∀ a b g:Nat,G a b g → nDvd a b → g=a
abbrev B := ∀ x y z:Nat,G x y z → z=x → nDvd x y
abbrev C := ∀ a:Nat,G a a a
abbrev D := ∀ a b g h:Nat,G a b g → G a b h → g=h
abbrev Bundle := nPair A (nPair B (nPair C D))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `StrongDvdReplay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.StrongDvdSequencePA.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA bundle mismatch"
  addDecl (.thmDecl {name := `Peanlib.StrongDvdSequencePA.laws,levelParams := [],type := ty,value := mkConst `StrongDvdReplay.exportedNegative})
theorem gcdEq (a b:Nat) (h:a∣b) : Nat.gcd a b=a := by
  apply Decidable.byContradiction; intro deny; apply laws; intro aLaw _
  exact deny (aLaw a b _ ((nGcdIff _ _ _).mpr rfl) ((nDvdIff _ _).mpr h))
theorem gcdOut (a b:Nat) (h:Nat.gcd a b=a) : a∣b := by
  apply (nDvdIff _ _).mp; intro deny; apply laws; intro _ rest; apply rest; intro bLaw _
  exact bLaw a b _ ((nGcdIff _ _ _).mpr rfl) h deny
theorem gcdSelf (n:Nat) : Nat.gcd n n=n := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro c _
  exact deny ((nGcdIff _ _ _).mp (c n)).symm
theorem strongIsDvd : ∀ {f : Nat→Nat}, Nat.IsStrongDvdSequence f → IsDvdSequence f := by
  intro f h a b hab
  exact gcdOut _ _ ((h a b).trans (congrArg f (gcdEq a b hab)))
theorem strongConst : ∀ n:Nat, Nat.IsStrongDvdSequence (fun _=>n) := by
  intro n a b; exact gcdSelf n
end Peanlib.StrongDvdSequencePA
#print axioms Peanlib.StrongDvdSequencePA.strongIsDvd
#print axioms Peanlib.StrongDvdSequencePA.strongConst

