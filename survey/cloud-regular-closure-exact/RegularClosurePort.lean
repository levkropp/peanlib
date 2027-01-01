import GroupPowerPort
import Mathlib.Algebra.Regular.Basic
namespace Peanlib.CloudRegularClosure
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u
section Multiplicative
variable {M:Type u} [Monoid M] {a:M}
theorem leftPow (n:Nat) (h:IsLeftRegular a):IsLeftRegular (a^n) := by
  refine propagate (fun n=>IsLeftRegular (a^n)) ?_ ?_ n
  · intro b c e;change a^0*b=a^0*c at e;rw [pow_zero,one_mul,one_mul] at e;exact e
  · intro k ih b c e;change a^(k+1)*b=a^(k+1)*c at e;rw [leftSucc,mul_assoc,mul_assoc] at e;exact ih (h e)
theorem rightPow (n:Nat) (h:IsRightRegular a):IsRightRegular (a^n) := by
  refine propagate (fun n=>IsRightRegular (a^n)) ?_ ?_ n
  · intro b c e;change b*a^0=c*a^0 at e;rw [pow_zero,mul_one,mul_one] at e;exact e
  · intro k ih b c e;change b*a^(k+1)=c*a^(k+1) at e;rw [pow_succ,←mul_assoc,←mul_assoc] at e;exact ih (h e)
theorem regularPow (n:Nat) (h:IsRegular a):IsRegular (a^n) :=
  ⟨leftPow n h.left,rightPow n h.right⟩
theorem leftPowIff {n:Nat} (hn:0<n):IsLeftRegular (a^n)↔IsLeftRegular a := by
  refine ⟨?_,leftPow n⟩
  intro h b c e
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    change a*b=a*c at e
    apply h
    change a^(k+1)*b=a^(k+1)*c
    rw [pow_succ,mul_assoc,mul_assoc,e]
theorem rightPowIff {n:Nat} (hn:0<n):IsRightRegular (a^n)↔IsRightRegular a := by
  refine ⟨?_,rightPow n⟩
  intro h b c e
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    change b*a=c*a at e
    apply h
    change b*a^(k+1)=c*a^(k+1)
    rw [leftSucc,←mul_assoc,←mul_assoc,e]
theorem regularPowIff {n:Nat} (hn:0<n):IsRegular (a^n)↔IsRegular a :=
  ⟨fun h=>⟨(leftPowIff hn).mp h.left,(rightPowIff hn).mp h.right⟩,regularPow n⟩
end Multiplicative
section Additive
variable {M:Type u} [AddMonoid M] {a:M}
theorem leftScalar (n:Nat) (h:IsAddLeftRegular a):IsAddLeftRegular (n•a) := by
  refine propagate (fun n=>IsAddLeftRegular (n•a)) ?_ ?_ n
  · intro b c e;change (0:Nat)•a+b=(0:Nat)•a+c at e;rw [zero_nsmul,zero_add,zero_add] at e;exact e
  · intro k ih b c e;change (k+1)•a+b=(k+1)•a+c at e;rw [scalarSuccLeft,add_assoc,add_assoc] at e;exact ih (h e)
theorem rightScalar (n:Nat) (h:IsAddRightRegular a):IsAddRightRegular (n•a) := by
  refine propagate (fun n=>IsAddRightRegular (n•a)) ?_ ?_ n
  · intro b c e;change b+(0:Nat)•a=c+(0:Nat)•a at e;rw [zero_nsmul,add_zero,add_zero] at e;exact e
  · intro k ih b c e;change b+(k+1)•a=c+(k+1)•a at e;rw [succ_nsmul,←add_assoc,←add_assoc] at e;exact ih (h e)
theorem regularScalar (n:Nat) (h:IsAddRegular a):IsAddRegular (n•a) :=
  ⟨leftScalar n h.left,rightScalar n h.right⟩
theorem leftScalarIff {n:Nat} (hn:0<n):IsAddLeftRegular (n•a)↔IsAddLeftRegular a := by
  refine ⟨?_,leftScalar n⟩
  intro h b c e
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    change a+b=a+c at e
    apply h
    change (k+1)•a+b=(k+1)•a+c
    rw [succ_nsmul,add_assoc,add_assoc,e]
theorem rightScalarIff {n:Nat} (hn:0<n):IsAddRightRegular (n•a)↔IsAddRightRegular a := by
  refine ⟨?_,rightScalar n⟩
  intro h b c e
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    change b+a=c+a at e
    apply h
    change b+(k+1)•a=c+(k+1)•a
    rw [scalarSuccLeft,←add_assoc,←add_assoc,e]
theorem regularScalarIff {n:Nat} (hn:0<n):IsAddRegular (n•a)↔IsAddRegular a :=
  ⟨fun h=>⟨(leftScalarIff hn).mp h.left,(rightScalarIff hn).mp h.right⟩,regularScalar n⟩
end Additive
end Peanlib.CloudRegularClosure
#print axioms Peanlib.CloudRegularClosure.leftPow
#print axioms Peanlib.CloudRegularClosure.rightPow
#print axioms Peanlib.CloudRegularClosure.regularPow
#print axioms Peanlib.CloudRegularClosure.leftPowIff
#print axioms Peanlib.CloudRegularClosure.rightPowIff
#print axioms Peanlib.CloudRegularClosure.regularPowIff
#print axioms Peanlib.CloudRegularClosure.leftScalar
#print axioms Peanlib.CloudRegularClosure.rightScalar
#print axioms Peanlib.CloudRegularClosure.regularScalar
#print axioms Peanlib.CloudRegularClosure.leftScalarIff
#print axioms Peanlib.CloudRegularClosure.rightScalarIff
#print axioms Peanlib.CloudRegularClosure.regularScalarIff
