import PellRecurrenceSupport
namespace Peanlib.CheckedPellSquareDiv
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure SquareDivCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 indexDvd : ∀ a d n t x y z w, nle 2 a → a*a=d+1 → nPell a d n x y → nPell a d t z w → nDvd (y*y) w → nDvd y t

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:SquareDivCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem indexDvdCF (C:SquareDivCert) (a:Nat) (a1:1<a) {n t:Nat} (h:ynClean a a1 n*ynClean a a1 n∣ynClean a a1 t) : ynClean a a1 n∣t :=
 (nDvdIff _ _).mp (C.indexDvd a (a*a-1) n t _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) (actualTrace C a a1 n) (actualTrace C a a1 t) ((nDvdIff _ _).mpr h))
end Peanlib.CheckedPellSquareDiv
#print axioms Peanlib.CheckedPellSquareDiv.indexDvdCF
