import PellRecurrenceSupport
namespace Peanlib.CheckedPellClassifier
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
structure ClassifierCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 classifier : ∀ a d n i j xi yi xj yj xn yn, nle 2 a → a*a=d+1 → nle 1 i → nle i n → nMod xn xj xi → nPell a d i xi yi → nPell a d j xj yj → nPell a d n xn yn → ¬nMod (4*n) j i → nMod (4*n) (j+i) 0
theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:ClassifierCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl
theorem classifierCF (C:ClassifierCert) (a:Nat) (a1:1<a) {i j n:Nat} (ipos:0<i) (hin:i≤n) (h:sameMod (xnClean a a1 n) (xnClean a a1 j) (xnClean a a1 i)) : sameMod (4*n) j i ∨ sameMod (4*n) (j+i) 0 := by
 cases Nat.decEq (j%(4*n)) (i%(4*n)) with
 | isTrue e => exact Or.inl e
 | isFalse ne =>
    exact Or.inr ((nModEqIff _ _ _).mp (C.classifier a (a*a-1) n i j _ _ _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) ((nltIff _ _).mpr ipos) ((nleIff _ _).mpr hin) ((nModEqIff _ _ _).mpr h) (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n) (fun no=>ne ((nModEqIff _ _ _).mp no))))
end Peanlib.CheckedPellClassifier
#print axioms Peanlib.CheckedPellClassifier.classifierCF
