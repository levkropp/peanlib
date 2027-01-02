import PellRecurrenceSupport
namespace PellMatHost.CheckedPellSolution
open PellMatHost.CheckedPellRecurrence PellMatHost.Compare
structure SolutionCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 complete : ∀ a d, nle 2 a → a*a=d+1 → ∀ y x, x*x=d*(y*y)+1 → nEx fun n=>nPell a d n x y
theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (PellMatHost.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem sqFromSub {x y d:Nat} (h:x*x-d*y*y=1) : x*x=d*(y*y)+1 := by
 have hle : d*y*y≤x*x := by
   cases Nat.decLe (d*y*y) (x*x) with
   | isTrue e => exact e
   | isFalse e => exact False.elim (Nat.noConfusion (h.symm.trans (PellMatHost.Compare.subZero (Nat.le_of_lt (Nat.lt_of_not_ge e)))))
 have same : (x*x-d*y*y)+d*y*y=x*x := (Nat.add_comm _ _).trans (PellMatHost.Compare.addSub hle)
 exact same.symm.trans (by rw [h]; exact (Nat.add_comm 1 _).trans (congrArg (·+1) (PellMatHost.Compare.mulAssoc d y y)))
theorem pairBound (a d:Nat) (a1:1<a) (n:Nat) : n+1≤(pairNat a d n).1 := by
 induction n with
 | zero => exact Nat.le_refl 1
 | succ n ih =>
   have hp : 1≤(pairNat a d n).1 := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) ih
   have h1 : (pairNat a d n).1+1≤(pairNat a d n).1+(pairNat a d n).1 := Nat.add_le_add_left hp _
   have h2 : (pairNat a d n).1+(pairNat a d n).1≤(pairNat a d n).1*a := by
     rw [← Nat.mul_two]
     exact Nat.mul_le_mul_left _ a1
   exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _)))
theorem boundedDec (p:Nat→Prop) (dec:∀ k, Decidable (p k)) (bound:Nat) :
    (∃ n, n≤bound ∧ p n) ∨ (∀ n, n≤bound → ¬p n) := by
 induction bound with
 | zero =>
   cases dec 0 with
   | isTrue h => exact Or.inl ⟨0,Nat.le_refl _,h⟩
   | isFalse h => exact Or.inr (fun n hn => by rw [Nat.eq_zero_of_le_zero hn]; exact h)
 | succ b ih =>
   cases ih with
   | inl h =>
     obtain ⟨n,hn,hp⟩ := h
     exact Or.inl ⟨n,Nat.le_trans hn (Nat.le_succ b),hp⟩
   | inr h =>
     cases dec (b+1) with
     | isTrue hp => exact Or.inl ⟨b+1,Nat.le_refl _,hp⟩
     | isFalse hp =>
       exact Or.inr (fun n hn => by
         cases Nat.decEq n (b+1) with
         | isTrue e => rw [e]; exact hp
         | isFalse e => exact h n (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hn e)))
theorem completeCF (C:SolutionCert) (a:Nat) (a1:1<a) {x y:Nat} (hp:x*x-(a*a-1)*y*y=1) : ∃ n, x=xnClean a a1 n ∧ y=ynClean a a1 n := by
 let p : Nat→Prop := fun n => x=xnClean a a1 n ∧ y=ynClean a a1 n
 have dec : ∀ n, Decidable (p n) := fun n => inferInstanceAs (Decidable (_ = _ ∧ _ = _))
 cases boundedDec p dec x with
 | inl w =>
   obtain ⟨n,_,q⟩ := w
   exact ⟨n,q⟩
 | inr no =>
   exact False.elim (C.complete a (a*a-1) ((nltIff _ _).mpr a1) (paramCF a a1) y x (sqFromSub hp) (fun n h =>
     have q := readPell h
     have eqx : x=xnClean a a1 n := congrArg Prod.fst q
     have eqy : y=ynClean a a1 n := congrArg Prod.snd q
     have nLe : n≤x := Nat.le_trans (Nat.le_succ n) (eqx ▸ pairBound a (a*a-1) a1 n)
     no n nLe ⟨eqx,eqy⟩))
end PellMatHost.CheckedPellSolution
#print axioms PellMatHost.CheckedPellSolution.completeCF
#print axioms PellMatHost.CheckedPellSolution.paramCF
#print axioms PellMatHost.CheckedPellSolution.sqFromSub
#print axioms PellMatHost.CheckedPellSolution.pairBound
#print axioms PellMatHost.CheckedPellSolution.boundedDec
#print axioms Nat.sub_eq_zero_of_le
#print axioms Nat.lt_of_not_ge
#print axioms Nat.mul_assoc
#print axioms Nat.lt_of_le_of_ne
#print axioms Nat.le_of_lt_succ
#print axioms Nat.decLe
