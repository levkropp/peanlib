import Replay
import FinRotateOrbitExact
namespace Peanlib.FinRotateSupportSemantic
open Peanlib.Compare Peanlib.CycleRangeCF Peanlib.CycleOrbitCF Peanlib.CycleOrbitExact Peanlib.FinRotateOrbitExact
open Equiv.Perm
set_option linter.unusedVariables false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
abbrev NoFixLaw := ∀ i j y : Nat, nle 1 i → nle j i → CycleG i j y → y ≠ j
abbrev Cert5 := nPair Cert4 NoFixLaw
private theorem base (c:Cert5) : Cert4 := fun no=>c (fun law _=>law no)
def MoveCF (n:Nat) : Prop := ∀ x:Fin n, (rotatePermCF n).toFun x ≠ x
theorem move (c:Cert5) (n:Nat) : MoveCF (n+2) := by
  intro k h
  change rotateFwdCF k=k at h
  have e := (rotateFwdLastCF k).symm.trans h
  have g : CycleG (n+1) k.val k.val := (congrArg Fin.val e) ▸ cycleGraphCF (Fin.last (n+1)) k
  exact c (fun _ law=>law (n+1) k.val k.val ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le n)))
    ((nleIff _ _).mpr (Nat.le_of_lt_succ k.isLt)) g rfl)
theorem moveLe (c:Cert5) {n:Nat} (h:2≤n) : MoveCF n := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have q : k+2=n := (Nat.add_comm k 2).trans e
  exact q ▸ move c k
def RawSupport : Prop := ∀ {n:Nat}, support (finRotate (n+2))=Finset.univ
def RawSupportLe : Prop := ∀ {n:Nat}, 2≤n→support (finRotate n)=Finset.univ
def RawCycleType : Prop := ∀ {n:Nat}, cycleType (finRotate (n+2))={(n+2:Nat)}
def RawCycleTypeLe : Prop := ∀ {n:Nat}, 2≤n→cycleType (finRotate n)={n}
def CodedSupport : Prop := ∀ {n:Nat}, MoveCF (n+2)
def CodedSupportLe : Prop := ∀ {n:Nat}, 2≤n→MoveCF n
def CodedCycleType : Prop := ∀ {n:Nat}, isCycleCF (rotatePermCF (n+2)) ∧ MoveCF (n+2)
def CodedCycleTypeLe : Prop := ∀ {n:Nat}, 2≤n→isCycleCF (rotatePermCF n) ∧ MoveCF n
theorem codedSupport : CodedSupport := by
  intro n
  exact move Replay.exportedNegative n
theorem codedSupportLe : CodedSupportLe := by
  intro n h
  exact moveLe Replay.exportedNegative h
theorem codedCycleType : CodedCycleType := by
  intro n
  exact ⟨rotateCycle (base Replay.exportedNegative) n,move Replay.exportedNegative n⟩
theorem codedCycleTypeLe : CodedCycleTypeLe := by
  intro n h
  exact ⟨rotateCycleLe (base Replay.exportedNegative) h,moveLe Replay.exportedNegative h⟩
private theorem supportToMove (n:Nat) (h:support (finRotate n)=Finset.univ) : MoveCF n := by
  intro k
  have hm : k ∈ support (finRotate n) := h.symm ▸ Finset.mem_univ k
  exact mem_support.mp hm
private theorem moveToSupport (n:Nat) (h:MoveCF n) : support (finRotate n)=Finset.univ := by
  ext k
  exact ⟨fun _=>Finset.mem_univ k,fun _=>mem_support.mpr (h k)⟩
private theorem rotateEq (n:Nat) : finRotate n=rotatePermCF n := by
  cases n <;> rfl
private theorem cyclePropBridge {n:Nat} (f:Equiv.Perm (Fin n)) : f.IsCycle ↔ isCycleCF f := by
  constructor
  · intro h
    obtain ⟨x,hx,hy⟩ := h
    refine ⟨x,hx,?_⟩
    intro y hne
    obtain ⟨k,hk⟩ := hy hne
    refine ⟨k,?_⟩
    cases k <;> exact hk
  · intro h
    obtain ⟨x,hx,hy⟩ := h
    refine ⟨x,hx,?_⟩
    intro y hne
    obtain ⟨k,hk⟩ := hy hne
    refine ⟨k,?_⟩
    cases k <;> exact hk
private theorem cycleToBoth (n:Nat) (h:cycleType (finRotate n)={n}) : isCycleCF (rotatePermCF n) ∧ MoveCF n := by
  have hc : Multiset.card (cycleType (finRotate n))=1 := by rw [h]; rfl
  have hi : (finRotate n).IsCycle := card_cycleType_eq_one.mp hc
  have hs : (support (finRotate n)).card=n := by rw [←sum_cycleType,h]; rfl
  have hsu : support (finRotate n)=Finset.univ := (Finset.card_eq_iff_eq_univ (support (finRotate n))).mp (hs.trans (Fintype.card_fin n).symm)
  exact ⟨(rotateEq n) ▸ (cyclePropBridge (finRotate n)).mp hi,supportToMove n hsu⟩
private theorem bothToCycle (n:Nat) (h:isCycleCF (rotatePermCF n) ∧ MoveCF n) : cycleType (finRotate n)={n} := by
  have hi : (finRotate n).IsCycle := (cyclePropBridge (finRotate n)).mpr ((rotateEq n).symm ▸ h.1)
  have hs := moveToSupport n h.2
  rw [hi.cycleType,hs]
  simp
theorem supportRawToCoded (h:RawSupport) : CodedSupport := fun {n}=>supportToMove (n+2) (@h n)
theorem supportCodedToRaw (h:CodedSupport) : RawSupport := fun {n}=>moveToSupport (n+2) (@h n)
theorem supportEquivalence : RawSupport ↔ CodedSupport := ⟨supportRawToCoded,supportCodedToRaw⟩
theorem supportLeRawToCoded (h:RawSupportLe) : CodedSupportLe := fun {n} hn=>supportToMove n (h hn)
theorem supportLeCodedToRaw (h:CodedSupportLe) : RawSupportLe := fun {n} hn=>moveToSupport n (h hn)
theorem supportLeEquivalence : RawSupportLe ↔ CodedSupportLe := ⟨supportLeRawToCoded,supportLeCodedToRaw⟩
theorem cycleTypeRawToCoded (h:RawCycleType) : CodedCycleType := fun {n}=>cycleToBoth (n+2) (@h n)
theorem cycleTypeCodedToRaw (h:CodedCycleType) : RawCycleType := fun {n}=>bothToCycle (n+2) (@h n)
theorem cycleTypeEquivalence : RawCycleType ↔ CodedCycleType := ⟨cycleTypeRawToCoded,cycleTypeCodedToRaw⟩
theorem cycleTypeLeRawToCoded (h:RawCycleTypeLe) : CodedCycleTypeLe := fun {n} hn=>cycleToBoth n (h hn)
theorem cycleTypeLeCodedToRaw (h:CodedCycleTypeLe) : RawCycleTypeLe := fun {n} hn=>bothToCycle n (h hn)
theorem cycleTypeLeEquivalence : RawCycleTypeLe ↔ CodedCycleTypeLe := ⟨cycleTypeLeRawToCoded,cycleTypeLeCodedToRaw⟩
end Peanlib.FinRotateSupportSemantic
#print axioms Peanlib.FinRotateSupportSemantic.codedSupport
#print axioms Peanlib.FinRotateSupportSemantic.codedSupportLe
#print axioms Peanlib.FinRotateSupportSemantic.codedCycleType
#print axioms Peanlib.FinRotateSupportSemantic.codedCycleTypeLe
#print axioms Peanlib.FinRotateSupportSemantic.supportRawToCoded
#print axioms Peanlib.FinRotateSupportSemantic.supportCodedToRaw
#print axioms Peanlib.FinRotateSupportSemantic.supportEquivalence
#print axioms Peanlib.FinRotateSupportSemantic.supportLeRawToCoded
#print axioms Peanlib.FinRotateSupportSemantic.supportLeCodedToRaw
#print axioms Peanlib.FinRotateSupportSemantic.supportLeEquivalence
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeRawToCoded
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeCodedToRaw
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeEquivalence
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeRawToCoded
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeCodedToRaw
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeEquivalence