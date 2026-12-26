import AntidiagonalDivisorFoldExact
import Mathlib.NumberTheory.ArithmeticFunction.Defs
namespace Peanlib.ArithMult
open Peanlib.AntidiagonalDivisorFold
universe u
abbrev MultCF {R : Type u} [MonoidWithZero R] (f : @ZeroHom Nat R ⟨0⟩ inferInstance) : Prop :=
  f.toFun 1 = 1 ∧ ∀ {m n : Nat}, Nat.gcd m n = 1 → f.toFun (m*n) = f.toFun m * f.toFun n

theorem exactMapDiv {R : Type u} [GroupWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {l d : Nat} (hdl : d ∣ l) (hl : Nat.gcd (l/d) d = 1) (hd : f.toFun d ≠ 0) :
    f.toFun (l/d) = f.toFun l / f.toFun d := by
  have he := hf.2 hl
  have p := (quotientProduct certProduct l d).mp hdl
  have p' : l / d * d = l := (Nat.mul_comm _ _).trans p
  rw [p'] at he
  rw [div_eq_mul_inv, he, mul_assoc, mul_inv_cancel₀ hd, mul_one]
end Peanlib.ArithMult
#print axioms Peanlib.ArithMult.exactMapDiv
#print axioms Nat.gcd
#print axioms div_eq_of_eq_mul

#print axioms div_eq_mul_inv
#print axioms mul_inv_cancel₀
#print axioms mul_assoc

