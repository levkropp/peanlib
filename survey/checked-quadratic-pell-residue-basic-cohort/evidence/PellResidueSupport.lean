import PellRecurrenceSupport
namespace Peanlib.CheckedPellResidue
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure ResidueCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 monoSmall : ∀ a d i j n x y z w xm ym ri rj, nle 2 a → nle i.succ j → nle j.succ n →
   nPell a d i x y → nPell a d j z w → nPell a d n xm ym → nRem x xm ri → nRem z xm rj → nle ri.succ rj
 doubleNext : ∀ a d n x y z w, nle 2 a → a*a=d+1 → nPell a d n x y → nPell a d n.succ z w → 2*x=z → nPair (a=2) (n=0)

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:ResidueCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem monoSmallCF (C:ResidueCert) (a:Nat) (a1:1<a) {i j n:Nat} (ij:i<j) (jn:j<n) :
 xnClean a a1 i % xnClean a a1 n < xnClean a a1 j % xnClean a a1 n :=
 (nltIff _ _).mp (C.monoSmall a (a*a-1) i j n _ _ _ _ _ _ _ _ ((nltIff _ _).mpr a1) ((nltIff _ _).mpr ij) ((nltIff _ _).mpr jn)
  (actualTrace C a a1 i) (actualTrace C a a1 j) (actualTrace C a a1 n) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl))
theorem doubleNextCF (C:ResidueCert) (a:Nat) (a1:1<a) {n:Nat} (h:2*xnClean a a1 n=xnClean a a1 (n+1)) : a=2 ∧ n=0 := by
 have H := C.doubleNext a (a*a-1) n _ _ _ _ ((nltIff _ _).mpr a1) (paramCF a a1) (actualTrace C a a1 n) (actualTrace C a a1 (n+1)) h
 exact ⟨Decidable.byContradiction (fun no=>H (fun p _=>no p)),Decidable.byContradiction (fun no=>H (fun _ p=>no p))⟩
end Peanlib.CheckedPellResidue
#print axioms Peanlib.CheckedPellResidue.monoSmallCF
#print axioms Peanlib.CheckedPellResidue.doubleNextCF
