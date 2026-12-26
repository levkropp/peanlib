import FinCycleRangeExact
namespace Peanlib.CycleIntervalCF
open Peanlib.Compare Peanlib.CycleRangeCF
set_option linter.style.haveILetI false
set_option genInjectivity false
set_option backward.match.sparseCases false
private theorem subLeCF (n k:Nat) : n-k≤n := by
  induction k with
  | zero => exact Nat.le_refl n
  | succ k ih => exact Nat.le_trans (Nat.pred_le _) ih
private theorem undoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
private theorem subAddCF {m k:Nat} (h : m ≤ k) : m+(k-m)=k := by
  obtain ⟨d,e⟩ := Nat.le.dest h
  have ed : d=k-m := (undoCF m d).symm.trans (congrArg (fun w=>w-m) e)
  exact (congrArg (Nat.add m) ed).symm.trans e
private theorem diffEqCF (n i:Nat) (hi:i≤n) : n-(n-i)=i := by
  have e : (n-i)+i=n := (Nat.add_comm _ _).trans (subAddCF hi)
  exact ((undoCF (n-i) i).symm.trans (congrArg (fun w=>w-(n-i)) e)).symm
private theorem subBoundCF {n i j:Nat} (hij:i≤j) (hj:j < n) : j-i<n-i := by
  have hs : i+(j-i) < i+(n-i) := by
    rw [subAddCF hij, subAddCF (Nat.le_trans hij (Nat.le_of_lt hj))]
    exact hj
  exact Nat.lt_of_add_lt_add_left hs
private theorem subFinValCF {n:Nat} (i j:Fin n) (h : i.val≤j.val) : (Fin.sub j i).val=j.val-i.val := by
  have hp : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hb : j.val-i.val<n := Nat.lt_of_le_of_lt (subLeCF _ _) j.isLt
  have e : (n-i.val)+j.val=n+(j.val-i.val) := calc
    (n-i.val)+j.val = (n-i.val)+(i.val+(j.val-i.val)) := congrArg (Nat.add (n-i.val)) (subAddCF h).symm
    _ = ((n-i.val)+i.val)+(j.val-i.val) := (Nat.add_assoc _ _ _).symm
    _ = n+(j.val-i.val) := congrArg (fun x=>x+(j.val-i.val)) ((Nat.add_comm _ _).trans (subAddCF (Nat.le_of_lt i.isLt)))
  change ((n-i.val)+j.val)%n=j.val-i.val
  symm
  apply (nmodIff _ _ _).mp
  rw [e]
  intro deny
  apply deny
  · intro hn
    exact False.elim (Nat.ne_of_gt hp hn)
  · intro _ reject
    apply reject
    · exact (nltIff _ _).mpr hb
    · intro no
      exact no 1 (congrArg (fun t=>t+(j.val-i.val)) (Nat.mul_one n))
def cutCF {n:Nat} (i j:Fin n) (h:i.val≤j.val) : Fin (n-i.val) :=
  (Fin.sub j i).castLT (subFinValCF i j h ▸ subBoundCF h j.isLt)
def shiftCF {n:Nat} (i:Fin n) (a:Fin (n-i.val)) : Fin n :=
  ⟨a.val+(n-(n-i.val)), Eq.mp (congrArg (fun z=>a.val+(n-(n-i.val)) < z) (subAddCF (subLeCF n i.val))) (Nat.add_lt_add_right a.isLt _)⟩
abbrev rangeCF' {n:Nat} (i k:Fin n) : Prop := ∃ a:Fin (n-i.val), shiftCF i a=k
def inverseShiftCF {n:Nat} (i k:Fin n) (h:rangeCF' i k) : Fin (n-i.val) :=
  (chooseXCF (fun a=>shiftCF i a=k) (List.finRange (n-i.val)) (by
    obtain ⟨a,ha⟩:=h
    exact ⟨a,memFinRangeCF a,ha⟩)).val
universe u v
private theorem pmapMemCF {α:Type u} {β:Type v} {P:α→Prop} (f:∀ a,P a→β) (l:List α) (h:∀ a∈l,P a) (a:α) (ha:a∈l) :
    f a (h a ha) ∈ List.pmap f l h := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    cases ha with
    | head =>
      change f a _ ∈ f a _ :: List.pmap f xs (fun b hb=>h b (List.Mem.tail a hb))
      exact List.Mem.head _
    | tail _ hmem =>
      change f a _ ∈ f x _ :: List.pmap f xs (fun a ha=>h a (List.Mem.tail x ha))
      exact List.Mem.tail _ (ih (fun a ha=>h a (List.Mem.tail x ha)) hmem)
private theorem attachMemCF {α:Type u} (l:List α) (x:{a//a∈l}) : x∈l.attach := by
  cases x with
  | mk a ha => exact pmapMemCF (P:=fun b=>b∈l) (fun b hb=>(⟨b,hb⟩:{x//x∈l})) l (fun b hb=>hb) a ha
private def completeDecCF {α:Type u} (p:α→Prop) [dp:DecidablePred p] (l:List α) (allMem:∀ a:α,a∈l) : Decidable (∃ a,p a) :=
  let q : {a//a∈l} → Prop := fun a => p a.val
  let d0 : Decidable (∃ a∈l.attach,q a) := @List.decidableBEx _ q (fun a=>dp a.val) l.attach
  let d1 : Decidable (∃ a∈l.attach,q a) := @decidable_of_iff _ _ ⟨id,id⟩ d0
  let d2 : Decidable (∃ a, ∃ (_:a∈l),p a) := @decidable_of_iff _ _
    ⟨fun ⟨a,_,ha⟩=>⟨a.val,a.property,ha⟩,fun ⟨a,hm,ha⟩=>⟨⟨a,hm⟩,attachMemCF l ⟨a,hm⟩,ha⟩⟩ d1
  let d3 : Decidable (∃ a∈l,p a) := @decidable_of_iff _ _
    ⟨fun ⟨a,hm,ha⟩=>⟨a,hm,ha⟩,fun ⟨a,hm,ha⟩=>⟨a,hm,ha⟩⟩ d2
  @decidable_of_iff _ _ ⟨fun ⟨a,_,ha⟩=>⟨a,ha⟩,fun ⟨a,ha⟩=>⟨a,allMem a,ha⟩⟩ d3
def shiftDecCF {n:Nat} (i k:Fin n) : Decidable (rangeCF' i k) :=
  completeDecCF (fun a=>shiftCF i a=k) (List.finRange (n-i.val)) memFinRangeCF
private def splitCF {n:Nat} (i k:Fin n) : {a//rangeCF' i a}⊕{a//¬rangeCF' i a} :=
  @dite ({a//rangeCF' i a}⊕{a//¬rangeCF' i a}) (rangeCF' i k) (shiftDecCF i k) (fun h=>Sum.inl ⟨k,h⟩) (fun h=>Sum.inr ⟨k,h⟩)
private def liftFwdCF {n:Nat} (i j:Fin n) (h:i.val≤j.val) (k:{a//rangeCF' i a}) : {a//rangeCF' i a} :=
  ⟨shiftCF i (cycleFwdCF (cutCF i j h) (inverseShiftCF i k.val k.property)), ⟨cycleFwdCF (cutCF i j h) (inverseShiftCF i k.val k.property),rfl⟩⟩
def intervalFwdCF {n:Nat} (i j k:Fin n) : Fin n :=
  if h:i.val≤j.val then Sum.elim Subtype.val Subtype.val (Sum.map (liftFwdCF i j h) id (splitCF i k)) else k
def shiftRaw {n:Nat} (i:Fin n) (a:Fin (n-i.val)) : Fin n := Fin.natAdd_castLEEmb (Nat.sub_le n i.val) a
def inverseShiftRaw {n:Nat} (i k:Fin n) (h:rangeCF' i k) : Fin (n-i.val) :=
  (Fin.natAdd_castLEEmb (Nat.sub_le n i.val)).invOfMemRange ⟨k,h⟩
def shiftDecRaw {n:Nat} (i k:Fin n) : Decidable (rangeCF' i k) :=
  Fintype.decidableMemRangeFintype (Fin.natAdd_castLEEmb (Nat.sub_le n i.val)) k
def intervalInsideRaw {n:Nat} (i j k:Fin n) (h:i.val≤j.val) : Fin n := ((Fin.cycleRange ((Fin.sub j i).castLT (subBoundCF h j.isLt |> fun hb=>subFinValCF i j h ▸ hb))).extendDomain (Fin.natAdd_castLEEmb (Nat.sub_le n i.val)).toEquivRange) k
def intervalInsideCF {n:Nat} (i j k:Fin n) (h:i.val≤j.val) : Fin n := Sum.elim Subtype.val Subtype.val (Sum.map (liftFwdCF i j h) id (splitCF i k))
def intervalFwdRaw {n:Nat} (i j k:Fin n) : Fin n := (Fin.cycleIcc i j) k
private theorem graphSmallCF {i j y:Nat} (g:CycleG i j y) (h:j < i) : y=j+1 := by
  have hn : nRem j.succ i.succ j.succ := by
    intro deny
    apply deny
    · intro _; rfl
    · intro _ reject
      apply reject
      · exact (nltIff _ _).mpr (Nat.succ_lt_succ h)
      · intro no
        exact no 0 ((congrArg (fun z=>z+j.succ) (Nat.mul_zero i.succ)).trans (Nat.zero_add j.succ))
  apply Decidable.byContradiction
  intro no
  exact g (fun hit _=>no (((nmodIff _ _ _).mp (hit ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.le_of_lt h))))).trans ((nmodIff _ _ _).mp hn).symm))
private theorem graphSelfCF {i y:Nat} (g:CycleG i i y) : y=0 := by
  have hn : nRem i.succ i.succ 0 := by
    intro deny
    apply deny
    · intro he; exact he.symm
    · intro _ reject
      apply reject
      · exact (nltIff _ _).mpr (Nat.zero_lt_succ _)
      · intro no
        exact no 1 ((Nat.add_zero (i.succ*1)).trans (Nat.mul_one i.succ))
  apply Decidable.byContradiction
  intro no
  exact g (fun hit _=>no (((nmodIff _ _ _).mp (hit ((nleIff _ _).mpr (Nat.le_refl _)))).trans ((nmodIff _ _ _).mp hn).symm))
private theorem graphLargeCF {i j y:Nat} (g:CycleG i j y) (h:i < j) : y=j := by
  apply Decidable.byContradiction
  intro no
  exact g (fun _ miss=>no (miss ((nltIff _ _).mpr h)))
private theorem graphNotSmallCF {i j:Nat} (h:¬j < i) (e:j≠i) : i < j :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun q=>e q.symm)
private theorem graphInjCF {i j k y:Nat} (g:CycleG i j y) (h:CycleG i k y) : j=k := by
  by_cases a:j < i
  · have e := graphSmallCF g a
    by_cases b:k < i
    · exact Nat.succ.inj (e.symm.trans (graphSmallCF h b))
    · by_cases q:k=i
      · subst k
        exact False.elim (Nat.noConfusion (e.symm.trans (graphSelfCF h)))
      · have hk := graphNotSmallCF b q
        have eqv := e.symm.trans (graphLargeCF h hk)
        exact False.elim (Nat.not_lt_of_ge (eqv ▸ Nat.succ_le_of_lt a) hk)
  · by_cases q:j=i
    · subst j
      have e := graphSelfCF g
      by_cases b:k < i
      · exact False.elim (Nat.noConfusion ((graphSmallCF h b).symm.trans e))
      · by_cases q:k=i
        · exact q.symm
        · have hk := graphNotSmallCF b q
          exact False.elim (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) ((graphLargeCF h hk).symm.trans e))
    · have hj := graphNotSmallCF a q
      have e := graphLargeCF g hj
      by_cases b:k < i
      · have eqv := (graphSmallCF h b).symm.trans e
        exact False.elim (Nat.not_lt_of_ge (eqv ▸ Nat.succ_le_of_lt b) hj)
      · by_cases q:k=i
        · subst k
          exact False.elim (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) (e.symm.trans (graphSelfCF h)))
        · exact e.symm.trans (graphLargeCF h (graphNotSmallCF b q))
private theorem graphOutCF {i j y z:Nat} (g:CycleG i j y) (h:CycleG i j z) : y=z := by
  by_cases a:j < i
  · exact (graphSmallCF g a).trans (graphSmallCF h a).symm
  · by_cases q:j=i
    · subst j; exact (graphSelfCF g).trans (graphSelfCF h).symm
    · have hj := graphNotSmallCF a q
      exact (graphLargeCF g hj).trans (graphLargeCF h hj).symm
private theorem cycleBackFwdCF {n:Nat} (i j:Fin n) : cycleBackCF i (cycleFwdCF i j)=j :=
  Fin.eq_of_val_eq (graphInjCF (cycleBackGraphCF i (cycleFwdCF i j)) (cycleGraphCF i j))
private theorem cycleFwdBackCF {n:Nat} (i j:Fin n) : cycleFwdCF i (cycleBackCF i j)=j :=
  Fin.eq_of_val_eq (graphOutCF (cycleGraphCF i (cycleBackCF i j)) (cycleBackGraphCF i j))
private def liftBackCF {n:Nat} (i j:Fin n) (h:i.val≤j.val) (k:{a//rangeCF' i a}) : {a//rangeCF' i a} :=
  ⟨shiftCF i (cycleBackCF (cutCF i j h) (inverseShiftCF i k.val k.property)), ⟨cycleBackCF (cutCF i j h) (inverseShiftCF i k.val k.property),rfl⟩⟩
private def intervalInsideBackCF {n:Nat} (i j k:Fin n) (h:i.val≤j.val) : Fin n :=
  Sum.elim Subtype.val Subtype.val (Sum.map (liftBackCF i j h) id (splitCF i k))
private theorem shiftInverseCF {n:Nat} (i k:Fin n) (h:rangeCF' i k) : shiftCF i (inverseShiftCF i k h)=k :=
  (chooseXCF (fun a=>shiftCF i a=k) (List.finRange (n-i.val)) (by
    obtain ⟨a,ha⟩:=h
    exact ⟨a,memFinRangeCF a,ha⟩)).property.2
private theorem cancelRightCF {a b c:Nat} (h:a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)
private theorem inverseShiftOwnCF {n:Nat} (i:Fin n) (a:Fin (n-i.val)) (h:rangeCF' i (shiftCF i a)) :
    inverseShiftCF i (shiftCF i a) h=a := by
  apply Fin.eq_of_val_eq
  exact cancelRightCF (congrArg Fin.val (shiftInverseCF i (shiftCF i a) h))
theorem insideFwdAtCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) (h:rangeCF' i k) :
    intervalInsideCF i j k hr=shiftCF i (cycleFwdCF (cutCF i j hr) (inverseShiftCF i k h)) := by
  unfold intervalInsideCF splitCF
  rw [dif_pos h]
  rfl
private theorem insideBackAtCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) (h:rangeCF' i k) :
    intervalInsideBackCF i j k hr=shiftCF i (cycleBackCF (cutCF i j hr) (inverseShiftCF i k h)) := by
  unfold intervalInsideBackCF splitCF
  rw [dif_pos h]
  rfl
theorem outsideFwdAtCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) (h:¬rangeCF' i k) :
    intervalInsideCF i j k hr=k := by
  unfold intervalInsideCF splitCF
  rw [dif_neg h]
  rfl
private theorem outsideBackAtCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) (h:¬rangeCF' i k) :
    intervalInsideBackCF i j k hr=k := by
  unfold intervalInsideBackCF splitCF
  rw [dif_neg h]
  rfl
private theorem intervalLeftInvCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) :
    intervalInsideBackCF i j (intervalInsideCF i j k hr) hr=k := by
  letI : Decidable (rangeCF' i k) := shiftDecCF i k
  by_cases h:rangeCF' i k
  · rw [insideFwdAtCF i j k hr h]
    let a := cycleFwdCF (cutCF i j hr) (inverseShiftCF i k h)
    have ha : rangeCF' i (shiftCF i a) := ⟨a,rfl⟩
    change intervalInsideBackCF i j (shiftCF i a) hr=k
    rw [insideBackAtCF i j (shiftCF i a) hr ha,inverseShiftOwnCF i a ha]
    change shiftCF i (cycleBackCF (cutCF i j hr) (cycleFwdCF (cutCF i j hr) (inverseShiftCF i k h)))=k
    rw [cycleBackFwdCF]
    exact shiftInverseCF i k h
  · rw [outsideFwdAtCF i j k hr h,outsideBackAtCF i j k hr h]
private theorem intervalRightInvCF {n:Nat} (i j k:Fin n) (hr:i.val≤j.val) :
    intervalInsideCF i j (intervalInsideBackCF i j k hr) hr=k := by
  letI : Decidable (rangeCF' i k) := shiftDecCF i k
  by_cases h:rangeCF' i k
  · rw [insideBackAtCF i j k hr h]
    let a := cycleBackCF (cutCF i j hr) (inverseShiftCF i k h)
    have ha : rangeCF' i (shiftCF i a) := ⟨a,rfl⟩
    change intervalInsideCF i j (shiftCF i a) hr=k
    rw [insideFwdAtCF i j (shiftCF i a) hr ha,inverseShiftOwnCF i a ha]
    change shiftCF i (cycleFwdCF (cutCF i j hr) (cycleBackCF (cutCF i j hr) (inverseShiftCF i k h)))=k
    rw [cycleFwdBackCF]
    exact shiftInverseCF i k h
  · rw [outsideBackAtCF i j k hr h,outsideFwdAtCF i j k hr h]
def intervalPermCF {n:Nat} (i j:Fin n) : Equiv.Perm (Fin n) :=
  if h:i.val≤j.val then
    ⟨fun k=>intervalInsideCF i j k h,fun k=>intervalInsideBackCF i j k h,fun k=>intervalLeftInvCF i j k h,fun k=>intervalRightInvCF i j k h⟩
  else ⟨id,id,fun _=>rfl,fun _=>rfl⟩
def intervalApplyCF {n:Nat} (i j k:Fin n) : Fin n := (intervalPermCF i j).toFun k
theorem shiftValCF {n:Nat} (i:Fin n) (a:Fin (n-i.val)) : i.val+a.val=(shiftCF i a).val := by
  change i.val+a.val=a.val+(n-(n-i.val))
  exact (Nat.add_comm _ _).trans (congrArg (Nat.add a.val) (diffEqCF n i.val (Nat.le_of_lt i.isLt)).symm)
theorem rangeOfLeCF {n:Nat} (i k:Fin n) (h:i.val≤k.val) : rangeCF' i k := by
  let a : Fin (n-i.val) := ⟨k.val-i.val,subBoundCF h k.isLt⟩
  exact ⟨a,Fin.eq_of_val_eq ((shiftValCF i a).symm.trans (subAddCF h))⟩
theorem cutShiftCF {n:Nat} (i j:Fin n) (h:i.val≤j.val) : i.val+(cutCF i j h).val=j.val :=
  (congrArg (Nat.add i.val) (subFinValCF i j h)).trans (subAddCF h)
theorem intervalApplyLeCF {n:Nat} (i j k:Fin n) (h:i.val≤j.val) :
    intervalApplyCF i j k=intervalInsideCF i j k h := by
  unfold intervalApplyCF intervalPermCF
  rw [dif_pos h]
theorem intervalApplyNoLeCF {n:Nat} (i j k:Fin n) (h:¬i.val≤j.val) : intervalApplyCF i j k=k := by
  unfold intervalApplyCF intervalPermCF
  rw [dif_neg h]
  rfl
theorem intervalGraphInputsCF {n:Nat} (i j k:Fin n) (h:i.val≤j.val) (hk:rangeCF' i k) :
    let d := cutCF i j h
    let e := inverseShiftCF i k hk
    let f := cycleFwdCF d e
    i.val+d.val=j.val ∧ i.val+e.val=k.val ∧ i.val+f.val=(intervalApplyCF i j k).val ∧ CycleG d.val e.val f.val := by
  dsimp only
  exact ⟨cutShiftCF i j h,(shiftValCF i (inverseShiftCF i k hk)).trans (congrArg Fin.val (shiftInverseCF i k hk)),
    (shiftValCF i _).trans (congrArg Fin.val ((intervalApplyLeCF i j k h).trans (insideFwdAtCF i j k h hk)).symm),
    cycleGraphCF _ _⟩
def intervalRawPerm {n:Nat} (i j:Fin n) : Equiv.Perm (Fin n) := Fin.cycleIcc i j
end Peanlib.CycleIntervalCF
#print axioms Peanlib.CycleIntervalCF.cutCF
#print axioms Peanlib.CycleIntervalCF.shiftCF
#print axioms Peanlib.CycleIntervalCF.inverseShiftCF
#print axioms Peanlib.CycleIntervalCF.shiftDecCF
#print axioms Peanlib.CycleIntervalCF.intervalPermCF
#print axioms Peanlib.CycleIntervalCF.intervalApplyCF
#print axioms Peanlib.CycleIntervalCF.intervalGraphInputsCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.shiftRaw) (mkConst `Peanlib.CycleIntervalCF.shiftCF) | throwError "raw shift mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.inverseShiftRaw) (mkConst `Peanlib.CycleIntervalCF.inverseShiftCF) | throwError "raw inverse shift mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.shiftDecRaw) (mkConst `Peanlib.CycleIntervalCF.shiftDecCF) | throwError "raw shift decision mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.intervalInsideRaw) (mkConst `Peanlib.CycleIntervalCF.intervalInsideCF) | throwError "raw interval inside mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.intervalFwdRaw) (mkConst `Peanlib.CycleIntervalCF.intervalApplyCF) | throwError "raw interval forward mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleIntervalCF.intervalRawPerm) (mkConst `Peanlib.CycleIntervalCF.intervalPermCF) | throwError "raw full interval permutation mismatch"
  IO.println "kernel native shifted finite interval forward identity"