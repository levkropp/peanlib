import FinCycleRangeExact
namespace Peanlib.CycleRangeInverse
open Peanlib.Compare Peanlib.CycleRangeCF Peanlib.CycleRangeExact
set_option linter.unusedVariables false
abbrev InjLaw := ∀ i j k y:Nat, CycleG i j y → CycleG i k y → j=k
abbrev InvZeroLaw := ∀ i j:Nat, CycleG i j 0 → j=i
abbrev AfterLaw := ∀ i j x z:Nat, CycleG i j x → AboveG i.succ x z → nPair (i=j→z=0) (i≠j→z=j.succ)
abbrev Cert2 := nPair Cert (nPair InjLaw (nPair InvZeroLaw AfterLaw))
theorem base (c:Cert2) : Cert := fun no => c (fun law _=>law no)
theorem inj (c:Cert2) {i j k y:Nat} (g:CycleG i j y) (h:CycleG i k y) : j=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun law _=>no (law i j k y g h)))
theorem inverseZero (c:Cert2) {n:Nat} (i:Fin n) : cycleBackCF i (zeroCF i)=i := by
  apply Fin.eq_of_val_eq
  apply Decidable.byContradiction
  intro no
  have g := cycleBackGraphCF i (zeroCF i)
  have hz := zeroVal (base c) i
  exact c (fun _ r=>r (fun _ r=>r (fun law _=>no (law i.val _ (hz ▸ g)))))
theorem inverseSucc (c:Cert2) {n:Nat} (i:Fin (n+1)) (j:Fin n) : cycleBackCF i j.succ=aboveCF i j := by
  apply Fin.eq_of_val_eq
  have g := cycleBackGraphCF i j.succ
  have h := cycleGraphCF i (aboveCF i j)
  have he := congrArg Fin.val (above (base c) i j)
  exact inj c g (he ▸ h)
def swapCF {n:Nat} (a b r:Fin n) : Fin n := if r=a then b else if r=b then a else r
theorem afterAbove (c:Cert2) {n:Nat} (i j:Fin n) : aboveCF i.succ (cycleFwdCF i j)=swapCF (zeroCF i.succ) i.succ j.succ := by
  let x := cycleFwdCF i j
  let z := aboveCF i.succ x
  have g := cycleGraphCF i j
  have h := aboveGraphCF i.succ x
  have hz := zeroVal (base c) i.succ
  have hne : j.succ ≠ zeroCF i.succ := by
    intro e
    have hv := congrArg Fin.val e
    exact Nat.noConfusion (hv.trans hz)
  apply Fin.eq_of_val_eq
  unfold swapCF
  rw [if_neg hne]
  by_cases e : i=j
  · subst j
    rw [if_pos rfl]
    apply Eq.trans _ hz.symm
    apply Decidable.byContradiction
    intro no
    exact c (fun _ r=>r (fun _ r=>r (fun _ law=>law i.val i.val _ _ (cycleGraphCF i i) (aboveGraphCF i.succ (cycleFwdCF i i)) (fun eq0 _=>no (eq0 rfl)))))
  · have ee : j.succ ≠ i.succ := by
      intro q
      have v := congrArg Fin.val q
      exact e (Fin.eq_of_val_eq (Nat.succ.inj v).symm)
    rw [if_neg ee]
    apply Decidable.byContradiction
    intro no
    exact c (fun _ r=>r (fun _ r=>r (fun _ law=>law i.val j.val _ _ g h (fun _ ne0=>no (ne0 (fun ve=>e (Fin.eq_of_val_eq ve)))))))
end Peanlib.CycleRangeInverse
#print axioms Peanlib.CycleRangeInverse.inverseZero
#print axioms Peanlib.CycleRangeInverse.inverseSucc
#print axioms Peanlib.CycleRangeInverse.afterAbove