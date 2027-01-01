import PrimePowerPort
import Mathlib.NumberTheory.FLT.Basic
namespace Peanlib.CloudGenericFermatMono
open Peanlib.CloudNatCastMapPrime Peanlib.CloudPrimePowerGeneric
universe u
variable {R:Type u} [Semiring R] [NoZeroDivisors R]
private theorem oneNeZeroOfNonzero {a:R} (ha:a≠0) : (1:R)≠0 := by
  intro e
  apply ha
  calc
    a=1*a := (one_mul a).symm
    _=0*a := congrArg (fun x=>x*a) e
    _=0 := zero_mul a
private theorem nonzeroPower {a:R} (ha:a≠0) (n:Nat) : a^n≠0 := by
  refine propagate (fun k=>a^k≠0) ?_ ?_ n
  · rw [pow_zero];exact oneNeZeroOfNonzero ha
  · intro k ih e
    rw [pow_succ] at e
    exact (eq_zero_or_eq_zero_of_mul_eq_zero e).elim ih ha
theorem mono {m n:Nat} (hmn:m∣n) (hm:FermatLastTheoremWith R m) : FermatLastTheoremWith R n := by
  obtain ⟨k,e⟩:=hmn
  subst n
  intro a b c ha hb hc h
  have E (x:R) : x^(m*k)=(x^k)^m :=
    (congrArg (fun j=>x^j) (Nat.mul_comm m k)).trans (mulPow x k m)
  exact hm (a^k) (b^k) (c^k) (nonzeroPower ha k) (nonzeroPower hb k) (nonzeroPower hc k)
    (by rw [←E a,←E b,←E c];exact h)
#print axioms mono
end Peanlib.CloudGenericFermatMono
