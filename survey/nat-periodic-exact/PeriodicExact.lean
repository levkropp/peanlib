import GraphHost
import Replay
import Mathlib.Data.Nat.Periodic
import Lean.Elab.Command
namespace Peanlib.PeriodicExact
open Peanlib.Compare
set_option maxHeartbeats 64000000
abbrev G (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d:Nat,nDvd d a→nDvd d b→nDvd d g))
abbrev GLaw := ∀ a b g h:Nat,G a b g→G a (b+a) h→h=g
abbrev RLaw := ∀ a b x y:Nat,nRem (b+a) a x→nRem b a y→x=y
abbrev IdLaw := ∀ n m q r:Nat,nQuot n m q→nRem n m r→m*q+r=n
abbrev StepLaw := ∀ a r q:Nat,r+a*q.succ=(r+a*q)+a
abbrev ZeroLaw := ∀ a r:Nat,r+a*0=r
abbrev Bundle := nPair GLaw (nPair RLaw (nPair IdLaw (nPair StepLaw ZeroLaw)))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.PeriodicExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "periodic PA theorem mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PeriodicExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem periodicGcd : ∀ a:Nat,Function.Periodic (Nat.gcd a) a := by
  intro a b; apply Decidable.byContradiction; intro deny; apply laws; intro g _
  exact deny (g a b _ _ ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl))
theorem periodicMod : ∀ a:Nat,Function.Periodic (fun n=>n%a) a := by
  intro a b; apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro r _
  exact deny (r a b _ _ ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl))
theorem decomp (n a:Nat) : a*(n/a)+n%a=n := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro id _
  exact deny (id n a _ _ ((ndivIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl))
theorem step (a r q:Nat) : r+a*q.succ=(r+a*q)+a := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro s _
  exact deny (s a r q)
theorem initial (a r:Nat) : r+a*0=r := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ z
  exact deny (z a r)
theorem mapModNat : ∀ {α:Type u} {f:Nat→α} {a:Nat}, Function.Periodic f a → ∀ n:Nat,f (n%a)=f n := by
  intro α f a hp n
  have allQ : ∀ q r:Nat,f (r+a*q)=f r := by
    intro q; induction q with
    | zero=>intro r; exact congrArg f (initial a r)
    | succ q ih=>intro r; exact (congrArg f (step a r q)).trans ((hp (r+a*q)).trans (ih r))
  have e : n%a+a*(n/a)=n := (Nat.add_comm _ _).trans (decomp n a)
  exact (allQ (n/a) (n%a)).symm.trans (congrArg f e)
end Peanlib.PeriodicExact
#print axioms Peanlib.PeriodicExact.periodicGcd
#print axioms Peanlib.PeriodicExact.periodicMod
#print axioms Peanlib.PeriodicExact.mapModNat

