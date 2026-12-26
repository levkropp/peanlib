import FinCycleRangeClean
namespace Peanlib.CycleRangeExact
open Peanlib.Compare Peanlib.CycleRangeCF
set_option linter.unusedVariables false
abbrev CleanNZ (n:Nat) : Prop := @NeZero Nat ⟨0⟩ n
abbrev AboveG (i j x:Nat) := nPair (nle j.succ i → x=j) (nle i j → x=j.succ)
abbrev GtLaw := ∀ i j y:Nat, CycleG i j y → nle i.succ j → y=j
abbrev LtLaw := ∀ i j y:Nat, CycleG i j y → nle j.succ i → y=j.succ
abbrev EqLaw := ∀ i y:Nat, CycleG i i y → y=0
abbrev AddLaw := ∀ n i o z:Nat, nle i.succ.succ n → nRem 1 n o → nRem (i+o) n z → z=i.succ
abbrev ZeroLaw := ∀ n z:Nat, nRem 0 n z → z=0
abbrev AboveLaw := ∀ i j x y:Nat, CycleG i x y → AboveG i j x → y=j.succ
abbrev Cert := nPair GtLaw (nPair LtLaw (nPair EqLaw (nPair AddLaw (nPair ZeroLaw AboveLaw))))
private theorem gGt (c:Cert) {i j y:Nat} (g:CycleG i j y) (h : i < j) : y=j := by
  apply Decidable.byContradiction
  intro no
  exact c (fun law _=>no (law i j y g ((nltIff _ _).mpr h)))
private theorem gLt (c:Cert) {i j y:Nat} (g:CycleG i j y) (h : j < i) : y=j+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun law _=>no (law i j y g ((nltIff _ _).mpr h))))
private theorem gEq (c:Cert) {i y:Nat} (g:CycleG i i y) : y=0 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law i y g))))
def zeroCF {n:Nat} (i:Fin n) : Fin n := ⟨0%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
def oneCF {n:Nat} (i:Fin n) : Fin n := ⟨1%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
private theorem zeroVal (c:Cert) {n:Nat} (i:Fin n) : (zeroCF i).val=0 := by
  apply Decidable.byContradiction
  intro no
  have rem := (nmodIff 0 n (zeroCF i).val).mpr rfl
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law n _ rem))))))
private theorem addVal (c:Cert) {n:Nat} {i j:Fin n} (h:i.val < j.val) : (Fin.add i (oneCF i)).val=i.val+1 := by
  apply Decidable.byContradiction
  intro no
  have rem1 := (nmodIff 1 n (oneCF i).val).mpr rfl
  have rem2 := (nmodIff (i.val+(oneCF i).val) n (Fin.add i (oneCF i)).val).mpr rfl
  have hbound : i.val+1 < n := Nat.lt_of_le_of_lt h j.isLt
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law n i.val _ _ ((nltIff _ _).mpr hbound) rem1 rem2)))))
theorem gt (c:Cert) {n:Nat} {i j:Fin n} (h:i.val < j.val) : cycleFwdCF i j=j :=
  Fin.eq_of_val_eq (gGt c (cycleGraphCF i j) h)
theorem coeLt (c:Cert) {n:Nat} {i j:Fin n} (h:i.val < j.val) : (cycleFwdCF j i).val=i.val+1 :=
  gLt c (cycleGraphCF j i) h
theorem lt (c:Cert) {n:Nat} {i j:Fin n} (h:i.val < j.val) : cycleFwdCF j i=Fin.add i (oneCF i) :=
  Fin.eq_of_val_eq ((coeLt c h).trans (addVal c h).symm)
theorem self (c:Cert) {n:Nat} (i:Fin n) : cycleFwdCF i i=zeroCF i :=
  Fin.eq_of_val_eq ((gEq c (cycleGraphCF i i)).trans (zeroVal c i).symm)
theorem eqCase (c:Cert) {n:Nat} {i j:Fin n} (h:i=j) : cycleFwdCF j i=zeroCF i := by
  cases h
  exact self c i
theorem coeLe (c:Cert) {n:Nat} {i j:Fin n} (h:i.val ≤ j.val) : (cycleFwdCF j i).val=if i=j then 0 else i.val+1 := by
  by_cases e:i=j
  · subst j
    rw [if_pos rfl]
    exact gEq c (cycleGraphCF i i)
  · rw [if_neg e]
    exact coeLt c (Nat.lt_of_le_of_ne h (fun he=>e (Fin.eq_of_val_eq he)))
theorem le (c:Cert) {n:Nat} {i j:Fin n} (h:i.val ≤ j.val) : cycleFwdCF j i=if i=j then zeroCF i else Fin.add i (oneCF i) := by
  by_cases e:i=j
  · subst j
    rw [if_pos rfl]
    exact self c i
  · rw [if_neg e]
    exact lt c (Nat.lt_of_le_of_ne h (fun he=>e (Fin.eq_of_val_eq he)))
theorem applyCases (c:Cert) {n:Nat} (i j:Fin n) : cycleFwdCF i j=if j.val < i.val then Fin.add j (oneCF j) else if j=i then zeroCF j else j := by
  by_cases h:j.val < i.val
  · rw [if_pos h]
    exact lt c h
  · rw [if_neg h]
    by_cases e:j=i
    · rw [if_pos e]
      exact eqCase c e
    · rw [if_neg e]
      exact gt c (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun he=>e (Fin.eq_of_val_eq he.symm)))
def aboveCF {n:Nat} (i:Fin (n+1)) (j:Fin n) : Fin (n+1) :=
  if j.val < i.val then ⟨j.val,Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ else ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
private theorem aboveGraphCF {n:Nat} (i:Fin (n+1)) (j:Fin n) : AboveG i.val j.val (aboveCF i j).val := by
  intro deny
  apply deny
  · intro h
    unfold aboveCF
    rw [if_pos ((nltIff _ _).mp h)]
  · intro h
    unfold aboveCF
    rw [if_neg (Nat.not_lt_of_ge ((nleIff _ _).mp h))]
theorem above (c:Cert) {n:Nat} (i:Fin (n+1)) (j:Fin n) : cycleFwdCF i (aboveCF i j)=j.succ := by
  apply Fin.eq_of_val_eq
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law i.val j.val _ _ (cycleGraphCF i (aboveCF i j)) (aboveGraphCF i j)))))))
end Peanlib.CycleRangeExact
#print axioms Peanlib.CycleRangeExact.gt
#print axioms Peanlib.CycleRangeExact.coeLt
#print axioms Peanlib.CycleRangeExact.lt
#print axioms Peanlib.CycleRangeExact.self
#print axioms Peanlib.CycleRangeExact.eqCase
#print axioms Peanlib.CycleRangeExact.coeLe
#print axioms Peanlib.CycleRangeExact.le
#print axioms Peanlib.CycleRangeExact.applyCases
#print axioms Peanlib.CycleRangeExact.above


