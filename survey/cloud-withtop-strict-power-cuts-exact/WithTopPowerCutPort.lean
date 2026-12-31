import ZeroPower
import Mathlib.Algebra.Order.Ring.WithTop
namespace Peanlib.CloudWithTopPowerCut
universe u
variable {R:Type u} [d:DecidableEq R] [g:CommSemiring R] [o:PartialOrder R] [b:OrderBot R]
  [c:CanonicallyOrderedAdd R] [p:PosMulStrictMono R] [z:NoZeroDivisors R] [nt:Nontrivial R]
local instance (priority:=4000) cleanMWZ : MonoidWithZero R := g.toSemiring.toMonoidWithZero
local instance (priority:=4000) cleanM : Monoid R := cleanMWZ.toMonoid
local instance (priority:=4000) cleanLT : LT (WithTop R) := WithTop.instLT
local instance (priority:=4000) cleanWeakR : MulPosMono R where
  mul_le_mul_of_nonneg_right a ha x y hxy := by
    obtain ⟨w,rfl⟩:=c.toExistsAddOfLE.exists_add_of_le hxy
    rw [add_mul]
    exact c.le_self_add _ _
private theorem nonneg (a:R) : 0≤a := by
  have h:=c.le_add_self 0 a
  rw [add_zero] at h
  exact h
def powCF (x:WithTop R) (n:Nat) : WithTop R :=
  match x,n with
  | none,0=>some 1
  | none,_+1=>none
  | some a,n=>some (a^n)
include d b z nt in
theorem topStrict {n:Nat} (hn:n≠0) : ∀ {a b:WithTop R}, a<b → powCF a n < powCF b n := by
  intro a b hab
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>
    change WithBot.LT (α:=Rᵒᵈ) b a at hab
    cases hab with
    | bot_lt a=>
      change WithBot.LT (α:=Rᵒᵈ) none (some (a^(k+1:Nat)))
      exact WithBot.LT.bot_lt _
    | coe_lt_coe h=>
      exact WithBot.LT.coe_lt_coe (Peanlib.CloudZeroPower.baseLt h (nonneg _) (fun e=>Nat.noConfusion e))
include d b z nt in
theorem topLt {a b:WithTop R} (hab:a<b) {n:Nat} (hn:n≠0) : powCF a n < powCF b n :=
  topStrict hn hab
end Peanlib.CloudWithTopPowerCut
