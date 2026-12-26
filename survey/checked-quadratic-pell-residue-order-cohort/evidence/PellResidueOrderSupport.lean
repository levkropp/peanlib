import PellRecurrenceSupport
namespace Peanlib.CheckedPellResidueOrder
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nException (a n i j:Nat) := nPair (a=2) (nPair (n=1) (nPair (i=0) (j=2)))
structure OrderCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 monoFull : ∀ a d i j n xi yi xj yj xn yn ri rj, nle 2 a → a*a=d+1 → nle 1 n → nle i.succ j → nle j (2*n) → (j=n→False) → (nException a n i j→False) →
   nPell a d i xi yi → nPell a d j xj yj → nPell a d n xn yn → nRem xi xn ri → nRem xj xn rj → nle ri.succ rj

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:OrderCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl
theorem noException {a n i j:Nat} (h:¬(a=2 ∧ n=1 ∧ i=0 ∧ j=2)) : ¬nException a n i j :=
 fun H=>H (fun ha t=>t (fun hn u=>u (fun hi hj=>h ⟨ha,hn,hi,hj⟩)))
theorem monoFullCF (C:OrderCert) (a:Nat) (a1:1<a) {i j n:Nat} (npos:0<n) (ij:i<j) (jn:j≤2*n) (jnn:j≠n) (h:¬(a=2 ∧ n=1 ∧ i=0 ∧ j=2)) :
 xnClean a a1 i % xnClean a a1 n < xnClean a a1 j % xnClean a a1 n :=
 (nltIff _ _).mp (C.monoFull a (a*a-1) i j n _ _ _ _ _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) ((nltIff _ _).mpr npos) ((nltIff _ _).mpr ij) ((nleIff _ _).mpr jn) jnn (noException h)
  (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl))
end Peanlib.CheckedPellResidueOrder
#print axioms Peanlib.CheckedPellResidueOrder.monoFullCF
