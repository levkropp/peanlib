import PellRecurrenceSupport
namespace Peanlib.CheckedPellDivisibility
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure DivCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 mulDvd : ∀ a d m x y, nPell a d m x y → ∀ k z w, nPell a d (m*k) z w → nDvd y w
 dvdIff : ∀ a d m n x y z w, nle 2 a → a*a=d+1 → nPell a d m x y → nPell a d n z w →
   nPair (nDvd y w → nDvd m n) (nDvd m n → nDvd y w)

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:DivCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem mulDvdCF (C:DivCert) (a:Nat) (a1:1<a) (m k:Nat) : ynClean a a1 m ∣ ynClean a a1 (m*k) :=
 (nDvdIff _ _).mp (C.mulDvd a (a*a-1) m _ _ (actualTrace C a a1 m) k _ _ (actualTrace C a a1 (m*k)))
theorem dvdIffCF (C:DivCert) (a:Nat) (a1:1<a) (m n:Nat) : ynClean a a1 m ∣ ynClean a a1 n ↔ m ∣ n := by
 have H := C.dvdIff a (a*a-1) m n _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) (actualTrace C a a1 m) (actualTrace C a a1 n)
 constructor
 · intro hd
   exact (nDvdIff _ _).mp (fun no=>H (fun f _=>f ((nDvdIff _ _).mpr hd) no))
 · intro hd
   exact (nDvdIff _ _).mp (fun no=>H (fun _ f=>f ((nDvdIff _ _).mpr hd) no))
end Peanlib.CheckedPellDivisibility
#print axioms Peanlib.CheckedPellDivisibility.mulDvdCF
#print axioms Peanlib.CheckedPellDivisibility.dvdIffCF
