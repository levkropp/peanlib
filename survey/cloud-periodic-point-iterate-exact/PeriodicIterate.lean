import CastMapPrimePort
import Mathlib.Algebra.Ring.Periodic
namespace Peanlib.CloudPeriodicIterate
open Peanlib.CloudNatCastMapPrime
universe u
private theorem iterateAdd {A:Type u} (f:A→A) (k n:Nat) (a:A) :
    f^[k+n] a=f^[k] (f^[n] a) := by
  refine propagate (fun j=>∀ x:A,f^[k+j] x=f^[k] (f^[j] x)) ?_ ?_ n a
  · intro x;exact rfl
  · intro j ih x;exact ih (f x)
theorem periodicIterateIff {A:Type u} {f:A→A} {n:Nat} {a:A} :
    (∀ k:Nat,f^[k+n] a=f^[k] a) ↔ f^[n] a=a := by
  constructor
  · intro h;have h0 := h 0;rw [Nat.zero_add] at h0;exact h0
  · intro h k
    rw [iterateAdd f k n a,h]
theorem isPeriodicPtIterate {A:Type u} {f:A→A} {n:Nat} {a:A} :
    f^[n] a=a → ∀ k:Nat,f^[k+n] a=f^[k] a :=
  periodicIterateIff.mpr
end Peanlib.CloudPeriodicIterate
