import FiniteOrderPort
namespace Peanlib.CloudFiniteOrderLift
open Peanlib.CloudFiniteOrder Peanlib.CloudNatCastMapPrime
universe u
variable {M:Type u} [Monoid M]
private theorem semiPow {c a b:M} (h:c*a=b*c) (n:Nat) : c*a^n=b^n*c := by
  refine propagate (fun n=>c*a^n=b^n*c) ?_ ?_ n
  · rw [pow_zero,pow_zero,mul_one,one_mul]
  · intro k ih
    rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,h,←mul_assoc]
theorem conjFin {x y:M} (h:IsConj x y) (hx:IsOfFinOrder x) : IsOfFinOrder y := by
  obtain ⟨u,hu⟩:=h
  obtain ⟨n,hn,he⟩:=finMulIff.mp hx
  have hp:=semiPow hu n
  rw [he,mul_one] at hp
  have he' := congrArg (fun z:M=>z*(↑(u⁻¹):M)) hp
  rw [mul_assoc,u.mul_inv,mul_one] at he'
  exact finMulIff.mpr ⟨n,hn,he'.symm⟩
end Peanlib.CloudFiniteOrderLift
