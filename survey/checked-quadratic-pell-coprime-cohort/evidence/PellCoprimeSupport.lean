import PellRecurrenceSupport
namespace Peanlib.CheckedPellCoprime
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure CoprimeCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 common : ∀ a d, a*a=d+1 → ∀ n x y, nPell a d n x y → ∀ c, nDvd c x → nDvd c y → c=1

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))

theorem coprimeCF (C:CoprimeCert) (a:Nat) (h:1<a) (n:Nat) : Nat.Coprime (xnClean a h n) (ynClean a h n) :=
 (nCoprimeIff _ _).mp (C.common a (a*a-1) (paramCF a h) n _ _ ((pellIff C.total a (a*a-1) n _ _).mpr rfl))
end Peanlib.CheckedPellCoprime
#print axioms Peanlib.CheckedPellCoprime.paramCF
#print axioms Peanlib.CheckedPellCoprime.coprimeCF
