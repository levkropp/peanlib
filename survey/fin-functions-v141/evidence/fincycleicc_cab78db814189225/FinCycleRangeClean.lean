import FinXorNumGraph
import Mathlib.GroupTheory.Perm.Fin
import Lean.Elab.Command
namespace Peanlib.CycleRangeCF
universe u v
set_option linter.style.haveILetI false
set_option genInjectivity false
set_option backward.match.sparseCases false
private theorem chooseEmpty {α:Type u} {p:α→Prop} (h:∃ a ∈ ([]:List α),p a) : False := by
  obtain ⟨a,ha,_⟩ := h
  cases ha
private theorem chooseTail {α:Type u} {p:α→Prop} {a:α} {l:List α} (h:¬p a) (hEx:∃ b ∈ a::l,p b) : ∃ b∈l,p b := by
  obtain ⟨b,hb,hpb⟩ := hEx
  cases hb with
  | head => exact (h hpb).elim
  | tail _ hbl => exact ⟨b,hbl,hpb⟩
def chooseXCF {α:Type u} (p:α→Prop) [DecidablePred p] : (l:List α) → (∃ a∈l,p a) → {a // a∈l ∧ p a}
  | [],hp => (chooseEmpty hp).elim
  | x::xs,hp => if h:p x then ⟨x,List.Mem.head _,h⟩ else
      match chooseXCF p xs (chooseTail h hp) with
      | ⟨a,ha⟩ => ⟨a,List.Mem.tail x ha.1,ha.2⟩

private theorem loopKeepsCF {α:Type u} (n:Nat) (f:Fin n→α) (i:Nat) (hi:i≤n) (xs:List α) (a:α) (ha:a∈xs) :
    a∈Fin.foldr.loop n (fun k l=>f k::l) i hi xs := by
  induction i generalizing xs with
  | zero => exact ha
  | succ i ih =>
    change a∈Fin.foldr.loop n (fun k l=>f k::l) i (Nat.le_of_succ_le hi) (f ⟨i,hi⟩::xs)
    exact ih (Nat.le_of_succ_le hi) _ (List.Mem.tail _ ha)
private theorem loopMemCF {α:Type u} (n:Nat) (f:Fin n→α) (i:Nat) (hi:i≤n) (xs:List α) (j:Fin n) (hj : j.val < i) :
    f j∈Fin.foldr.loop n (fun k l=>f k::l) i hi xs := by
  induction i generalizing xs with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    change f j∈Fin.foldr.loop n (fun k l=>f k::l) i (Nat.le_of_succ_le hi) (f ⟨i,hi⟩::xs)
    by_cases h : j.val < i
    · exact ih (Nat.le_of_succ_le hi) _ h
    · have e : j = (⟨i,hi⟩:Fin n) := Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt h))
      rw [e]
      exact loopKeepsCF n f i (Nat.le_of_succ_le hi) _ _ (List.Mem.head _)
theorem memOfFnCF {α:Type u} (n:Nat) (f:Fin n→α) (i:Fin n) : f i ∈ List.ofFn f :=
  loopMemCF n f n (Nat.le_refl n) [] i i.isLt
theorem memFinRangeCF {n:Nat} (i:Fin n) : i∈List.finRange n := memOfFnCF n id i
abbrev rangeCF {n:Nat} (i j:Fin n) : Prop := ∃ a:Fin (i.val+1), Fin.castLE i.isLt a = j
private theorem rangeListExCF {n:Nat} (i j:Fin n) (h : rangeCF i j) : ∃ a∈List.finRange (i.val+1), Fin.castLE i.isLt a=j := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,memFinRangeCF a,ha⟩
def inverseCF {n:Nat} (i j:Fin n) (h : rangeCF i j) : Fin (i.val+1) := (chooseXCF (fun a=>Fin.castLE i.isLt a=j) (List.finRange (i.val+1)) (rangeListExCF i j h)).val
def inverseRaw {n:Nat} (i j:Fin n) (h : rangeCF i j) : Fin (i.val+1) := (Fin.castLEEmb i.isLt).invOfMemRange ⟨j,h⟩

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
def rangeDecCF {n:Nat} (i j:Fin n) : Decidable (rangeCF i j) :=
  completeDecCF (fun a:Fin (i.val+1)=>Fin.castLE i.isLt a=j) (List.finRange (i.val+1)) memFinRangeCF
def rangeDecRaw {n:Nat} (i j:Fin n) : Decidable (rangeCF i j) := Fintype.decidableMemRangeFintype (Fin.castLEEmb i.isLt) j

private theorem subAddCF {m k:Nat} (h : m ≤ k) : m+(k-m)=k := by
  obtain ⟨d,e⟩ := Nat.le.dest h
  have undo : ∀ x z:Nat,x+z-x=z := by
    intro x z
    induction x with
    | zero => exact Nat.zero_add z
    | succ x ih => exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
  have ed : d=k-m := (undo m d).symm.trans (congrArg (fun w=>w-m) e)
  exact (congrArg (Nat.add m) ed).symm.trans e
private def rightIndexCF {m n:Nat} (i:Fin (m+n)) (h : m ≤ i.val) : Fin n :=
  ⟨i.val-m,Nat.lt_of_add_lt_add_left ((subAddCF h).symm ▸ i.isLt)⟩
private theorem leftEqCF {m n:Nat} (i:Fin (m+n)) (h : i.val < m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
private theorem rightEqCF {m n:Nat} (i:Fin (m+n)) (h : m ≤ i.val) : Fin.natAdd m (rightIndexCF i h)=i := Fin.eq_of_val_eq (subAddCF h)
private def splitCF {m n:Nat} (i:Fin (m+n)) : Fin m ⊕ Fin n :=
  if h : i.val < m then @Eq.rec (Fin (m+n)) (Fin.castAdd n (i.castLT h)) (fun _ _=>Fin m⊕Fin n) (Sum.inl (i.castLT h)) i (leftEqCF i h)
  else @Eq.rec (Fin (m+n)) (Fin.natAdd m (rightIndexCF i (Nat.le_of_not_lt h))) (fun _ _=>Fin m⊕Fin n) (Sum.inr (rightIndexCF i (Nat.le_of_not_lt h))) i (rightEqCF i (Nat.le_of_not_lt h))
private def joinCF {m n:Nat} : Fin m⊕Fin n→Fin (m+n) := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
private def flipCF {m n:Nat} (i:Fin (m+n)) : Fin (n+m) := joinCF (splitCF i).swap
private def rotateFwdCF {n:Nat} (i:Fin (n+1)) : Fin (n+1) := Fin.cast (Nat.add_comm 1 n) (flipCF i)
private def rotateBackCF {n:Nat} (i:Fin (n+1)) : Fin (n+1) := flipCF (Fin.cast (Nat.add_comm n 1) i)
private def rangeSplitCF {n:Nat} (i j:Fin n) : {a//rangeCF i a}⊕{a//¬rangeCF i a} :=
  @dite ({a//rangeCF i a}⊕{a//¬rangeCF i a}) (rangeCF i j) (rangeDecCF i j) (fun h=>Sum.inl ⟨j,h⟩) (fun h=>Sum.inr ⟨j,h⟩)
private def rangeRotCF {n:Nat} (i:Fin n) (j:{a//rangeCF i a}) : {a//rangeCF i a} :=
  ⟨Fin.castLE i.isLt (rotateFwdCF (inverseCF i j.val j.property)),⟨rotateFwdCF (inverseCF i j.val j.property),rfl⟩⟩
private def rangeRotBackCF {n:Nat} (i:Fin n) (j:{a//rangeCF i a}) : {a//rangeCF i a} :=
  ⟨Fin.castLE i.isLt (rotateBackCF (inverseCF i j.val j.property)),⟨rotateBackCF (inverseCF i j.val j.property),rfl⟩⟩
def cycleFwdCF {n:Nat} (i j:Fin n) : Fin n := Sum.elim Subtype.val Subtype.val (Sum.map (rangeRotCF i) id (rangeSplitCF i j))
def cycleBackCF {n:Nat} (i j:Fin n) : Fin n := Sum.elim Subtype.val Subtype.val (Sum.map (rangeRotBackCF i) id (rangeSplitCF i j))
def rotateRawFwd {n:Nat} (i:Fin (n+1)) : Fin (n+1) := finRotate (n+1) i
def rotateRawBack {n:Nat} (i:Fin (n+1)) : Fin (n+1) := (finRotate (n+1)).symm i
def cycleFwdRaw {n:Nat} (i j:Fin n) : Fin n := i.cycleRange j
def cycleBackRaw {n:Nat} (i j:Fin n) : Fin n := i.cycleRange.symm j

open Peanlib.Compare
private theorem constTransportCF {α:Sort u} {β:Sort v} {a b:α} (e:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b e)=x := by cases e; rfl
private theorem splitLeftAtCF {m n:Nat} (i:Fin (m+n)) (h : i.val < m) : splitCF i = Sum.inl (i.castLT h) := by
  unfold splitCF
  rw [dif_pos h]
private theorem splitRightAtCF {m n:Nat} (i:Fin (m+n)) (h : m ≤ i.val) : splitCF i = Sum.inr (rightIndexCF i h) := by
  unfold splitCF
  rw [dif_neg (Nat.not_lt_of_ge h)]
  exact constTransportCF _ _
private theorem rotateValLtCF {n:Nat} (i:Fin (n+1)) (h : i.val < n) : (rotateFwdCF i).val=i.val+1 := by
  unfold rotateFwdCF flipCF
  rw [splitLeftAtCF i h]
  exact Nat.add_comm 1 i.val
private theorem rotateValEqCF {n:Nat} (i:Fin (n+1)) (h : i.val = n) : (rotateFwdCF i).val=0 := by
  unfold rotateFwdCF flipCF
  rw [splitRightAtCF i (Nat.le_of_eq h.symm)]
  change i.val-n=0
  rw [h,Nat.sub_self]
theorem rangeIffCF {n:Nat} (i j:Fin n) : rangeCF i j ↔ j.val < i.val+1 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h
    have e := congrArg Fin.val ha
    exact e ▸ a.isLt
  · intro h
    exact ⟨⟨j.val,h⟩,Fin.eq_of_val_eq rfl⟩
theorem inverseValueCF {n:Nat} (i j:Fin n) (h : rangeCF i j) : (inverseCF i j h).val=j.val :=
  congrArg Fin.val (chooseXCF (fun a=>Fin.castLE i.isLt a=j) (List.finRange (i.val+1)) (rangeListExCF i j h)).property.2
private theorem cycleFwdInsideCF {n:Nat} (i j:Fin n) (h : rangeCF i j) : cycleFwdCF i j = Fin.castLE i.isLt (rotateFwdCF (inverseCF i j h)) := by
  unfold cycleFwdCF rangeSplitCF
  rw [dif_pos h]
  rfl
private theorem cycleFwdOutsideCF {n:Nat} (i j:Fin n) (h : ¬rangeCF i j) : cycleFwdCF i j = j := by
  unfold cycleFwdCF rangeSplitCF
  rw [dif_neg h]
  rfl
-- j < i+1 in the PA graph is nle (j+1) (i+1).
abbrev CycleG (i j y:Nat) := nPair (nle j.succ i.succ → nRem j.succ i.succ y) (nle i.succ j → y=j)
private theorem remBelowCF (a m:Nat) (h : a < m) : nRem a m a := by
  intro deny
  apply deny
  · intro he
    rfl
  · intro hm reject
    apply reject
    · exact (nltIff _ _).mpr h
    · intro no
      exact no 0 ((congrArg (fun z=>z+a) (Nat.mul_zero m)).trans (Nat.zero_add a))
private theorem remSelfCF (m:Nat) (h : 0 < m) : nRem m m 0 := by
  intro deny
  apply deny
  · intro he
    exact he.symm
  · intro hm reject
    apply reject
    · exact (nltIff _ _).mpr h
    · intro no
      exact no 1 ((Nat.add_zero (m*1)).trans (Nat.mul_one m))
theorem cycleGraphCF {n:Nat} (i j:Fin n) : CycleG i.val j.val (cycleFwdCF i j).val := by
  intro deny
  apply deny
  · intro hj
    have h := (rangeIffCF i j).mpr ((nltIff _ _).mp hj)
    have ei := inverseValueCF i j h
    rw [cycleFwdInsideCF i j h]
    by_cases hlt : j.val < i.val
    · have hr := rotateValLtCF (inverseCF i j h) (ei.symm ▸ hlt)
      change nRem j.val.succ i.val.succ (rotateFwdCF (inverseCF i j h)).val
      rw [hr,ei]
      exact remBelowCF j.val.succ i.val.succ (Nat.succ_lt_succ hlt)
    · have eqj : j.val=i.val := Nat.le_antisymm (Nat.le_of_lt_succ ((nltIff _ _).mp hj)) (Nat.le_of_not_lt hlt)
      have hr := rotateValEqCF (inverseCF i j h) (ei.trans eqj)
      change nRem j.val.succ i.val.succ (rotateFwdCF (inverseCF i j h)).val
      rw [hr,eqj]
      exact remSelfCF i.val.succ (Nat.zero_lt_succ _)
  · intro hi
    have hn : ¬rangeCF i j := fun h=>Nat.not_lt_of_ge ((nltIff _ _).mp hi) ((rangeIffCF i j).mp h)
    exact congrArg Fin.val (cycleFwdOutsideCF i j hn)

private theorem rotateBackZeroCF {n:Nat} (i:Fin (n+1)) (h:i.val=0) : (rotateBackCF i).val=n := by
  unfold rotateBackCF flipCF
  have hlt : (Fin.cast (Nat.add_comm n 1) i).val < 1 := h.symm ▸ Nat.zero_lt_succ 0
  rw [splitLeftAtCF _ hlt]
  change n+i.val=n
  rw [h,Nat.add_zero]
private theorem rotateBackPosCF {n:Nat} (i:Fin (n+1)) (h : 0 < i.val) : (rotateBackCF i).val=i.val-1 := by
  unfold rotateBackCF flipCF
  have hge : 1 ≤ (Fin.cast (Nat.add_comm n 1) i).val := h
  rw [splitRightAtCF _ hge]
  rfl
private theorem cycleBackInsideCF {n:Nat} (i j:Fin n) (h : rangeCF i j) : cycleBackCF i j = Fin.castLE i.isLt (rotateBackCF (inverseCF i j h)) := by
  unfold cycleBackCF rangeSplitCF
  rw [dif_pos h]
  rfl
private theorem cycleBackOutsideCF {n:Nat} (i j:Fin n) (h : ¬rangeCF i j) : cycleBackCF i j = j := by
  unfold cycleBackCF rangeSplitCF
  rw [dif_neg h]
  rfl
private theorem predSuccCF (a:Nat) (h : 0 < a) : (a-1).succ=a := by
  cases a with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ a => rfl
private theorem backValInsideZero {n:Nat} (i j:Fin n) (h : rangeCF i j) (hz:j.val=0) : (cycleBackCF i j).val=i.val := by
  have e := inverseValueCF i j h
  rw [cycleBackInsideCF i j h]
  exact rotateBackZeroCF _ (e.trans hz)
private theorem backValInsidePos {n:Nat} (i j:Fin n) (h : rangeCF i j) (hp : 0 < j.val) : (cycleBackCF i j).val=j.val-1 := by
  have e := inverseValueCF i j h
  rw [cycleBackInsideCF i j h]
  exact (rotateBackPosCF _ (e.symm ▸ hp)).trans (congrArg (fun z=>z-1) e)
theorem cycleBackGraphCF {n:Nat} (i j:Fin n) : CycleG i.val (cycleBackCF i j).val j.val := by
  letI : Decidable (rangeCF i j) := rangeDecCF i j
  by_cases h : rangeCF i j
  · by_cases hz : j.val=0
    · have e := backValInsideZero i j h hz
      rw [e,hz]
      intro deny
      exact deny (fun _=>remSelfCF i.val.succ (Nat.zero_lt_succ _)) (fun bad=>(Nat.lt_irrefl _ ((nltIff _ _).mp bad)).elim)
    · have hp : 0 < j.val := Nat.lt_of_le_of_ne (Nat.zero_le _) (fun e=>hz e.symm)
      have e := backValInsidePos i j h hp
      have es := predSuccCF j.val hp
      have hj := (rangeIffCF i j).mp h
      rw [e]
      intro deny
      apply deny
      · intro _
        rw [es]
        exact remBelowCF j.val i.val.succ hj
      · intro bad
        have hl : i.val < j.val-1 := (nltIff _ _).mp bad
        have hh : i.val.succ < j.val := es ▸ Nat.succ_lt_succ hl
        exact (Nat.not_lt_of_ge (Nat.le_of_lt hj) hh).elim
  · have e := congrArg Fin.val (cycleBackOutsideCF i j h)
    rw [e]
    intro deny
    exact deny (fun bad=>False.elim (h ((rangeIffCF i j).mpr ((nltIff _ _).mp bad)))) (fun _=>rfl)
end Peanlib.CycleRangeCF
#print axioms Peanlib.CycleRangeCF.chooseXCF
#print axioms Peanlib.CycleRangeCF.memOfFnCF
#print axioms Peanlib.CycleRangeCF.inverseCF
#print axioms Peanlib.CycleRangeCF.rangeDecCF
#print axioms Peanlib.CycleRangeCF.cycleFwdCF
#print axioms Peanlib.CycleRangeCF.cycleBackCF
#print axioms Peanlib.CycleRangeCF.cycleGraphCF
#print axioms Peanlib.CycleRangeCF.cycleBackGraphCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let u := Level.param `u
  let .ok true := Kernel.isDefEq env {} (mkConst `List.chooseX [u]) (mkConst `Peanlib.CycleRangeCF.chooseXCF [u]) | throwError "native finite choose mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleRangeCF.inverseRaw) (mkConst `Peanlib.CycleRangeCF.inverseCF) | throwError "native inverse mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleRangeCF.rangeDecRaw) (mkConst `Peanlib.CycleRangeCF.rangeDecCF) | throwError "native range decision mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleRangeCF.cycleFwdRaw) (mkConst `Peanlib.CycleRangeCF.cycleFwdCF) | throwError "native forward cycleRange mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleRangeCF.cycleBackRaw) (mkConst `Peanlib.CycleRangeCF.cycleBackCF) | throwError "native inverse cycleRange mismatch"
  IO.println "kernel native choice, range decision and full cycleRange values definitional identities"





