import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Field.Rat
universe u
namespace Peanlib.ChooseSemifield
local instance liftedOrder : LinearOrder (ULift.{u} ℚ) := LinearOrder.lift' ULift.down ULift.down_injective
local instance liftedStrict : IsStrictOrderedRing (ULift.{u} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun {_ _}=>Iff.rfl) (fun {_ _}=>Iff.rfl)
abbrev RawUpper : Prop := ∀ {α : Type u} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] (r n:Nat), (n.choose r : α) ≤ (n^r : α) / r.factorial
abbrev RawStrict : Prop := ∀ {α : Type u} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] {n k:Nat}, n≠0 → 2≤k → (n.choose k : α) < (n^k : α) / k.factorial
abbrev RawLower : Prop := ∀ {α : Type u} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] (r n:Nat), (((n+1-r:Nat)^r:α) / r.factorial) ≤ n.choose r

theorem testUpper (h:RawUpper.{u}) (n k:Nat) : k.factorial*n.choose k≤n^k := by
  have hh := h (α:=ULift.{u} ℚ) k n
  have hp : (0:ULift.{u} ℚ) < (k.factorial:ULift.{u} ℚ) := by exact_mod_cast Nat.factorial_pos k
  have cr := (le_div_iff₀ hp).mp hh
  rw [Nat.mul_comm]
  exact_mod_cast cr

theorem testLower (h:RawLower.{u}) (n k:Nat) : (n+1-k)^k≤k.factorial*n.choose k := by
  have hh := h (α:=ULift.{u} ℚ) k n
  have hp : (0:ULift.{u} ℚ) < (k.factorial:ULift.{u} ℚ) := by exact_mod_cast Nat.factorial_pos k
  have cr := (div_le_iff₀ hp).mp hh
  rw [Nat.mul_comm]
  exact_mod_cast cr

theorem testStrict (h:RawStrict.{u}) (n k:Nat) (hn:n≠0) (hk:2≤k) : k.factorial*n.choose k<n^k := by
  have hh := h (α:=ULift.{u} ℚ) hn hk
  have hp : (0:ULift.{u} ℚ)<(k.factorial:ULift.{u} ℚ) := by exact_mod_cast Nat.factorial_pos k
  have cr := (lt_div_iff₀ hp).mp hh
  rw [Nat.mul_comm]
  exact_mod_cast cr

theorem testUpperTo (h:∀ n k:Nat,k.factorial*n.choose k≤n^k) : RawUpper.{u} := by
  intro α _ _ _ k n
  have hp : (0:α)<(k.factorial:α) := by exact_mod_cast Nat.factorial_pos k
  apply (le_div_iff₀ hp).mpr
  have hh:=h n k
  rw [Nat.mul_comm] at hh
  exact_mod_cast hh

theorem testStrictTo (h:∀ n k:Nat,n≠0→2≤k→k.factorial*n.choose k<n^k) : RawStrict.{u} := by
  intro α _ _ _ n k hn hk
  have hp : (0:α)<(k.factorial:α) := by exact_mod_cast Nat.factorial_pos k
  apply (lt_div_iff₀ hp).mpr
  have hh:=h n k hn hk
  rw [Nat.mul_comm] at hh
  exact_mod_cast hh

theorem testLowerTo (h:∀ n k:Nat,(n+1-k)^k≤k.factorial*n.choose k) : RawLower.{u} := by
  intro α _ _ _ k n
  have hp : (0:α)<(k.factorial:α) := by exact_mod_cast Nat.factorial_pos k
  apply (div_le_iff₀ hp).mpr
  have hh:=h n k
  rw [Nat.mul_comm] at hh
  exact_mod_cast hh
end Peanlib.ChooseSemifield
