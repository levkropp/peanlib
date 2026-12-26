import FinCycleIntervalClean
namespace Peanlib.CycleIntervalExact
open Peanlib.Compare Peanlib.CycleRangeCF Peanlib.CycleRangeExact Peanlib.CycleIntervalCF
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
abbrev RangeLaw := ∀ l e k:Nat, l+e=k → nle l k
abbrev RevLaw := ∀ l r:Nat, nle l.succ r → ¬nle r l
abbrev ShiftGtLaw := ∀ l r k d e f y:Nat, l+d=r → l+e=k → l+f=y → CycleG d e f → nle r.succ k → y=k
abbrev ShiftLastLaw := ∀ l r k d e f y:Nat, l+d=r → l+e=k → l+f=y → CycleG d e f → k=r → y=l
abbrev ShiftLtLaw := ∀ l r k d e f y:Nat, l+d=r → l+e=k → l+f=y → CycleG d e f → nle k.succ r → y=k.succ
abbrev Cert3 := nPair Cert (nPair RangeLaw (nPair RevLaw (nPair ShiftGtLaw (nPair ShiftLastLaw ShiftLtLaw))))
theorem base (c:Cert3) : Cert := fun no=>c (fun law _=>law no)
private theorem inRangeLe (c:Cert3) {n:Nat} (i k:Fin n) (h:rangeCF' i k) : i.val≤k.val := by
  obtain ⟨a,e⟩ := h
  have ha := (shiftValCF i a).trans (congrArg Fin.val e)
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun law _=>no ((nleIff _ _).mp (law i.val a.val k.val ha))))
private theorem reverseLe (c:Cert3) {a b:Nat} (h:a < b) : ¬b≤a := by
  intro no
  exact c (fun _ r=>r (fun _ r=>r (fun law _=>law a b ((nltIff _ _).mpr h) ((nleIff _ _).mpr no))))
private theorem graphGt (c:Cert3) {n:Nat} (i j k:Fin n) (h:i.val≤j.val) (hk:rangeCF' i k) (hgt:j.val < k.val) :
    (intervalApplyCF i j k).val=k.val := by
  obtain ⟨hr,he,hy,g⟩ := intervalGraphInputsCF i j k h hk
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law _ _ _ _ _ _ _ hr he hy g ((nltIff _ _).mpr hgt))))))
private theorem graphLast (c:Cert3) {n:Nat} (i j k:Fin n) (h:i.val≤j.val) (hk:rangeCF' i k) (e:k.val=j.val) :
    (intervalApplyCF i j k).val=i.val := by
  obtain ⟨hr,he,hy,g⟩ := intervalGraphInputsCF i j k h hk
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law _ _ _ _ _ _ _ hr he hy g e))))))
private theorem graphLt (c:Cert3) {n:Nat} (i j k:Fin n) (h:i.val≤j.val) (hk:rangeCF' i k) (hlt:k.val < j.val) :
    (intervalApplyCF i j k).val=k.val+1 := by
  obtain ⟨hr,he,hy,g⟩ := intervalGraphInputsCF i j k h hk
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law _ _ _ _ _ _ _ hr he hy g ((nltIff _ _).mpr hlt)))))))
theorem ofLt (c:Cert3) {n:Nat} {i j k:Fin n} (h:k.val < i.val) : intervalApplyCF i j k=k := by
  by_cases hr:i.val≤j.val
  · have no : ¬rangeCF' i k := fun ha=>reverseLe c h (inRangeLe c i k ha)
    exact (intervalApplyLeCF i j k hr).trans (outsideFwdAtCF i j k hr no)
  · exact intervalApplyNoLeCF i j k hr
theorem ofGt (c:Cert3) {n:Nat} {i j k:Fin n} (h:j.val < k.val) : intervalApplyCF i j k=k := by
  by_cases hr:i.val≤j.val
  · letI : Decidable (rangeCF' i k) := shiftDecCF i k
    by_cases hk:rangeCF' i k
    · exact Fin.eq_of_val_eq (graphGt c i j k hr hk h)
    · exact (intervalApplyLeCF i j k hr).trans (outsideFwdAtCF i j k hr hk)
  · exact intervalApplyNoLeCF i j k hr
theorem ofGeLt (c:Cert3) {n:Nat} {i j k:Fin n} (hik:i.val≤k.val) (hkj:k.val < j.val) :
    intervalApplyCF i j k=Fin.add k (oneCF k) :=
  Fin.eq_of_val_eq ((graphLt c i j k (Nat.le_trans hik (Nat.le_of_lt hkj)) (rangeOfLeCF i k hik) hkj).trans (addVal (base c) hkj).symm)
theorem ofLast (c:Cert3) {n:Nat} {i j:Fin n} (hij:i.val≤j.val) : intervalApplyCF i j j=i :=
  Fin.eq_of_val_eq (graphLast c i j j hij (rangeOfLeCF i j hij) rfl)
theorem ofLeLe (c:Cert3) {n:Nat} {i j k:Fin n} (hik:i.val≤k.val) (hkj:k.val≤j.val) :
    intervalApplyCF i j k=if k=j then i else Fin.add k (oneCF k) := by
  by_cases e:k=j
  · subst k
    rw [if_pos rfl]
    exact ofLast c hik
  · rw [if_neg e]
    exact ofGeLt c hik (Nat.lt_of_le_of_ne hkj (fun h=>e (Fin.eq_of_val_eq h)))
def idPermCF (n:Nat) : Equiv.Perm (Fin n) := ⟨id,id,fun _=>rfl,fun _=>rfl⟩
theorem reversePerm (c:Cert3) {n:Nat} {i j:Fin n} (h:i.val < j.val) : intervalPermCF j i=idPermCF n := by
  unfold intervalPermCF
  rw [dif_neg (reverseLe c h)]
  rfl
end Peanlib.CycleIntervalExact
#print axioms Peanlib.CycleIntervalExact.ofLt
#print axioms Peanlib.CycleIntervalExact.ofGt
#print axioms Peanlib.CycleIntervalExact.ofGeLt
#print axioms Peanlib.CycleIntervalExact.ofLast
#print axioms Peanlib.CycleIntervalExact.ofLeLe
#print axioms Peanlib.CycleIntervalExact.reversePerm