import CastMapPrimePort
import Mathlib.Algebra.Ring.Subring.Defs
namespace Peanlib.CloudSubringCast
open Peanlib.CloudNatCastMapPrime
universe u v
theorem genericNatCast {S:Type u} {R:Type v} [AddMonoidWithOne R] [SetLike S R] (s:S)
    [AddSubmonoidWithOneClass S R] (n:Nat) : (n:R)∈s := by
  refine propagate (fun k=>(k:R)∈s) ?_ ?_ n
  · rw [Nat.cast_zero];exact ZeroMemClass.zero_mem s
  · intro k ih;rw [Nat.cast_succ];exact AddMemClass.add_mem ih (OneMemClass.one_mem s)
theorem genericOfNat {S:Type u} {R:Type v} [AddMonoidWithOne R] [SetLike S R]
    [AddSubmonoidWithOneClass S R] (s:S) (n:Nat) [n.AtLeastTwo] : (OfNat.ofNat n : R)∈s := genericNatCast s n
theorem semiringPow {R:Type u} [Semiring R] (s:Subsemiring R) {x:R} (hx:s.carrier x) (n:Nat) :
    s.carrier (x^n) := by
  refine propagate (fun k=>s.carrier (x^k)) ?_ ?_ n
  · rw [pow_zero];exact s.one_mem'
  · intro k ih;rw [pow_succ];exact s.mul_mem' ih hx
theorem semiringSMul {R:Type u} [NonAssocSemiring R] (s:Subsemiring R) {x:R} (hx:s.carrier x) (n:Nat) :
    s.carrier (n•x) := by
  refine propagate (fun k=>s.carrier (k•x)) ?_ ?_ n
  · rw [zero_nsmul];exact s.zero_mem'
  · intro k ih;rw [succ_nsmul];exact s.add_mem' ih hx
private def semPow {R:Type u} [Semiring R] (s:Subsemiring R) (x:Subtype s.carrier) (n:Nat) :
    Subtype s.carrier := ⟨x.val^n,semiringPow s x.property n⟩
theorem semiringCoePow {R:Type u} [Semiring R] (s:Subsemiring R) (x:Subtype s.carrier) (n:Nat) :
    (semPow s x n).val=x.val^n := rfl
end Peanlib.CloudSubringCast
