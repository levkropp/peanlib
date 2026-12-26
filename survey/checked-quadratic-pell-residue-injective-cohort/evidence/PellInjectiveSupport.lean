import PellRecurrenceSupport
namespace Peanlib.CheckedPellInjective
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
abbrev nException (a n i j:Nat) := nPair (a=2) (nPair (n=1) (nPair (i=0) (j=2)))
abbrev nGuard (a n i j:Nat) := a=2→n=1→nPair (i=0→j≠2) (i=2→j≠0)
structure InjCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 injLe : ∀ a d n i j xi yi xj yj xn yn, nle 2 a → a*a=d+1 → nle i j → nle j (2*n) → nMod xn xi xj → ¬nException a n i j → nPell a d i xi yi → nPell a d j xj yj → nPell a d n xn yn → i=j
 inj : ∀ a d n i j xi yi xj yj xn yn, nle 2 a → a*a=d+1 → nle i (2*n) → nle j (2*n) → nMod xn xi xj → nGuard a n i j → nPell a d i xi yi → nPell a d j xj yj → nPell a d n xn yn → i=j
 inj4 : ∀ a d n i j xi yi xj yj xn yn, nle 2 a → a*a=d+1 → nle 1 i → nle i n → nle j (4*n) → nMod xn xj xi → nPell a d i xi yi → nPell a d j xj yj → nPell a d n xn yn → j≠i → j+i=4*n

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:InjCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl
theorem noException {a n i j:Nat} (h:¬(a=2 ∧ n=1 ∧ i=0 ∧ j=2)) : ¬nException a n i j :=
 fun H=>H (fun ha t=>t (fun hn u=>u (fun hi hj=>h ⟨ha,hn,hi,hj⟩)))
theorem guardCF {a n i j:Nat} (h:a=2→n=1→(i=0→j≠2)∧(i=2→j≠0)) : nGuard a n i j :=
 fun ha hn no=>no (h ha hn).1 (h ha hn).2

theorem injLeCF (C:InjCert) (a:Nat) (a1:1<a) {i j n:Nat} (ij:i≤j) (j2n:j≤2*n) (h:sameMod (xnClean a a1 n) (xnClean a a1 i) (xnClean a a1 j)) (hno:¬(a=2 ∧ n=1 ∧ i=0 ∧ j=2)) : i=j :=
 C.injLe a (a*a-1) n i j _ _ _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) ((nleIff _ _).mpr ij) ((nleIff _ _).mpr j2n) ((nModEqIff _ _ _).mpr h) (noException hno) (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n)
theorem injCF (C:InjCert) (a:Nat) (a1:1<a) {i j n:Nat} (i2n:i≤2*n) (j2n:j≤2*n) (h:sameMod (xnClean a a1 n) (xnClean a a1 i) (xnClean a a1 j)) (hguard:a=2→n=1→(i=0→j≠2)∧(i=2→j≠0)) : i=j :=
 C.inj a (a*a-1) n i j _ _ _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) ((nleIff _ _).mpr i2n) ((nleIff _ _).mpr j2n) ((nModEqIff _ _ _).mpr h) (guardCF hguard) (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n)
theorem inj4CF (C:InjCert) (a:Nat) (a1:1<a) {i j n:Nat} (ipos:0<i) (hin:i≤n) (j4n:j≤4*n) (h:sameMod (xnClean a a1 n) (xnClean a a1 j) (xnClean a a1 i)) : j=i ∨ j+i=4*n := by
 cases Nat.decEq j i with
 | isTrue e => exact Or.inl e
 | isFalse ne => exact Or.inr (C.inj4 a (a*a-1) n i j _ _ _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) ((nltIff _ _).mpr ipos) ((nleIff _ _).mpr hin) ((nleIff _ _).mpr j4n) ((nModEqIff _ _ _).mpr h) (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n) ne)
end Peanlib.CheckedPellInjective
#print axioms Peanlib.CheckedPellInjective.injLeCF
#print axioms Peanlib.CheckedPellInjective.injCF
#print axioms Peanlib.CheckedPellInjective.inj4CF
