import Replay
import PowerView
import Mathlib.FieldTheory.Finite.Basic
namespace Peanlib.FLTExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem universal : ∀ {p:Nat}, factorPrime p→∀ a:Nat, Nat.pow a p%p=a%p := by
  intro p hp a
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt other
  exact deny ((nModEqIff _ _ _).mp (flt p (primePAFromValue _ hp) a (Nat.pow a p) (powerWitness app a p)))
theorem fltOne : ∀ {p:Nat}, factorPrime p→∀ {n:Nat}, Nat.gcd n p=1→Nat.pow n (p-1)%p=1%p := by
  intro p hp n hc
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  have h := law p n (p-1) (Nat.pow n (p-1)) (primePAFromValue _ hp) ((nCoprimeIff n p).mpr hc) ((nsubIff _ _ _).mpr rfl) (powerWitness app n (p-1))
  exact deny ((nModEqIff _ _ _).mp h)
theorem fltRem : ∀ {p:Nat}, factorPrime p→∀ {n:Nat}, Nat.gcd n p=1→(Nat.pow n (p-1)-1)%p=0 := by
  intro p hp n hc
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law rem
  have h := rem p n (p-1) (Nat.pow n (p-1)) (Nat.pow n (p-1)-1) (primePAFromValue _ hp) ((nCoprimeIff n p).mpr hc) ((nsubIff _ _ _).mpr rfl) (powerWitness app n (p-1)) ((nsubIff _ _ _).mpr rfl)
  have ppos : 0<p := Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)
  have hzero : p*0+0=0 := (Nat.add_zero _).trans (Nat.mul_zero p)
  have zz : 0%p=0 := (Peanlib.Compare.splitUnique (m:=p) (a:=0/p) (b:=0) (r:=0%p) (s:=0) (Nat.mod_lt 0 ppos) ppos ((Peanlib.Compare.splitNat ppos 0).trans hzero.symm)).2
  exact deny (((nModEqIff _ _ _).mp h).trans zz)
end Peanlib.FLTExact
#print axioms Peanlib.FLTExact.universal
#print axioms Peanlib.FLTExact.fltOne
#print axioms Peanlib.FLTExact.fltRem
