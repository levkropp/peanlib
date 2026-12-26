import FiniteExact
import Mathlib.NumberTheory.ArithmeticFunction.Defs
namespace Peanlib.ArithSquarefree
universe u
abbrev MultCF {R : Type u} [MonoidWithZero R] (f : @ZeroHom Nat R ⟨0⟩ inferInstance) : Prop :=
  f.toFun 1 = 1 ∧ ∀ {m n : Nat}, Nat.gcd m n = 1 → f.toFun (m*n) = f.toFun m * f.toFun n

theorem exactZeroDvd {R : Type u} [MonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {m n : Nat} (hn : Peanlib.ScopeListSum.cleanSquarefree n) (hmn : m ∣ n)
    (h_zero : f.toFun m = 0) : f.toFun n = 0 := by
  obtain ⟨k, hk⟩ := hmn
  have hsq : Peanlib.ScopeListSum.cleanSquarefree (m*k) := hk ▸ hn
  have cop : Nat.gcd m k = 1 := Peanlib.ScopeListSum.digits_exact_cop hsq
  rw [hk, hf.2 cop, h_zero, zero_mul]
end Peanlib.ArithSquarefree
#print axioms Peanlib.ArithSquarefree.exactZeroDvd
