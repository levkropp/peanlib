import Replay
import SubsetView
namespace Peanlib.SmoothSubsetExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.SmoothSubsetView
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev CleanSmooth (n m:Nat) := m≠0 ∧ ∀ p∈cleanPrimeFactorsList m,p<n
abbrev BoundPA (n m:Nat) := ∀ p, PrimePA p → DvdGraphPA p m → NLt p n
abbrev BoundLePA (n m:Nat) := ∀ p, NLe p m → PrimePA p → DvdGraphPA p m → NLt p n
abbrev SmPA (n m:Nat) := NPair (m≠0) (BoundPA n m)
theorem smIff (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (n m:Nat) : SmPA n m ↔ CleanSmooth n m := by
  constructor
  · intro H
    have hm : m≠0 := fun no=>H (fun h _=>h no)
    refine ⟨hm,?_⟩
    intro p hp
    apply (nLtIff _ _).mp
    intro deny
    apply H
    intro nz bound
    exact bound p (primePAFromValue p (factorPrimeAtMember base evenLaw advance terminal leastPrime hp)) ((nDvdIff _ _).mpr (factorMemberDvdValue app product member hp)) deny
  · intro h deny
    exact deny h.1 (fun p pp dp => (nLtIff _ _).mpr (h.2 p (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs h.1 (primePAValue p pp) ((nDvdIff _ _).mp dp))))
theorem boundIff (n m:Nat) : BoundPA n m ↔ (∀ p, factorPrime p → p∣m → p<n) := by
  constructor
  · intro h p hp hd
    exact (nLtIff _ _).mp (h p (primePAFromValue p hp) ((nDvdIff _ _).mpr hd))
  · intro h p hp hd
    exact (nLtIff _ _).mpr (h p (primePAValue p hp) ((nDvdIff _ _).mp hd))
theorem boundLeIff (n m:Nat) : BoundLePA n m ↔ (∀ p≤m, factorPrime p → p∣m → p<n) := by
  constructor
  · intro h p le hp hd
    exact (nLtIff _ _).mp (h p ((nLeIff _ _).mpr le) (primePAFromValue p hp) ((nDvdIff _ _).mpr hd))
  · intro h p le hp hd
    exact (nLtIff _ _).mpr (h p ((nLeIff _ _).mp le) (primePAValue p hp) ((nDvdIff _ _).mp hd))
theorem bounded : ∀ {n m:Nat}, CleanSmooth n m ↔ m≠0 ∧ ∀ p≤m, factorPrime p → p∣m → p<n := by
  intro n m
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro previous rest
  apply previous
  intro app more
  apply more
  intro product more
  apply more
  intro member more
  apply more
  intro base more
  apply more
  intro evenLaw more
  apply more
  intro advance more
  apply more
  intro terminal more
  apply more
  intro leastPrime occurs
  apply rest
  intro law rest
  exact deny ((nBiIff (smIff app product member base evenLaw advance terminal leastPrime occurs n m) (nAndIff Iff.rfl (boundLeIff n m))).mp (law n m))
theorem unbounded : ∀ {n m:Nat}, CleanSmooth n m ↔ ∀ p, factorPrime p → p∣m → p<n := by
  intro n m
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro previous rest
  apply previous
  intro app more
  apply more
  intro product more
  apply more
  intro member more
  apply more
  intro base more
  apply more
  intro evenLaw more
  apply more
  intro advance more
  apply more
  intro terminal more
  apply more
  intro leastPrime occurs
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((nBiIff (smIff app product member base evenLaw advance terminal leastPrime occurs n m) (boundIff n m)).mp (law n m))
theorem divisorRangeUpperEq (a k : Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))

theorem divisorRangeMem (a k x : Nat) : x∈List.range' a k ↔ a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 (Eq.mp (congrArg (Nat.lt x) (Nat.add_zero a)) h.2))
  | succ k ih =>
    change x∈a::List.range' (a+1) k ↔ a≤x ∧ x<a+(k+1)
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨Nat.le_refl _,Nat.add_lt_add_left (Nat.zero_lt_succ k) x⟩
      | tail _ hm =>
        have h := (ih (a+1)).mp hm
        exact ⟨Nat.le_trans (Nat.le_succ a) h.1,Eq.mp (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩
    · intro h
      by_cases e:x=a
      · exact Eq.mpr (congrArg (fun t=>t∈a::List.range' (a+1) k) e) (List.Mem.head _)
      · exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun h=>e h.symm),
          Eq.mpr (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩)

theorem divisorRangeSnoc (a k : Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (divisorRangeUpperEq a k)))

theorem pairAppendAssoc (l m n : List Nat) : (l++m)++n=l++(m++n) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeLoopAppend (k : Nat) (l : List Nat) :
    List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e := divisorRangeSnoc 0 k
    have eq := e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((pairAppendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) eq.symm))

theorem cleanAppendNilNat (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeRange' (k : Nat) : List.range k=List.range' 0 k :=
  (cleanRangeLoopAppend k []).trans (cleanAppendNilNat _)

theorem cleanRangeMem (k d : Nat) : d∈List.range k ↔ d<k := by
  rw [cleanRangeRange']
  constructor
  · intro h
    exact Eq.mp (congrArg (Nat.lt d) (Nat.zero_add k)) ((divisorRangeMem 0 k d).mp h).2
  · intro h
    exact (divisorRangeMem 0 k d).mpr ⟨Nat.zero_le _,Eq.mpr (congrArg (Nat.lt d) (Nat.zero_add k)) h⟩

theorem filterMember (f:Nat→Bool) (l:List Nat) (d:Nat) : d∈l.filter f ↔ d∈l ∧ f d=true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro H
        cases H with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ H => exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hD := H.2
        cases H.1 with
        | head => exact List.Mem.head _
        | tail _ H => exact List.Mem.tail _ (ih.mpr ⟨H,hD⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro H; exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hd := H.2
        cases H.1 with
        | head => exact False.elim (h hd)
        | tail _ H => exact ih.mpr ⟨H,hd⟩

theorem fwd (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) {m n:Nat} (hm:CleanSmooth n m) : subset m n := by
  intro p hp
  have hmem := (factorDedupMem p (cleanPrimeFactorsList m)).mp hp
  have hPrime := factorPrimeAtMember base evenLaw advance terminal leastPrime hmem
  have e : pTest p=true := @decide_eq_true _ (Peanlib.FactorizationView.primeDecision p) hPrime
  exact (filterMember _ _ _).mpr ⟨(cleanRangeMem _ _).mpr (hm.2 _ hmem),e⟩
theorem back (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) {m n:Nat} (hm:m≠0) (h:rangeSubset m n) : BoundPA n m := by
  intro p pp dp
  apply (nLtIff _ _).mpr
  apply (cleanRangeMem _ _).mp
  apply h
  exact (factorDedupMem p (cleanPrimeFactorsList m)).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hm (primePAValue p pp) ((nDvdIff _ _).mp dp))
theorem subsetToRange {m n:Nat} (h:subset m n) : rangeSubset m n := by
  intro p hp; exact (filterMember _ _ _).mp (h hp) |>.1
theorem subsetForward : ∀ {m n:Nat}, CleanSmooth n m → subset m n := by
  intro m n hm p hp
  let : Decidable (p∈pBelow n) := factorsMemDec p _
  apply Decidable.byContradiction; intro deny; apply Replay.exportedNegative
  intro previous rest; apply previous
  intro app more; apply more
  intro product more; apply more
  intro member more; apply more
  intro base more; apply more
  intro evenLaw more; apply more
  intro advance more; apply more
  intro terminal more; apply more
  intro leastPrime occurs
  exact deny (fwd base evenLaw advance terminal leastPrime hm hp)
theorem subsetBackward : ∀ {m n:Nat}, m≠0 → rangeSubset m n → CleanSmooth n m := by
  intro m n hm h
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro previous rest; apply previous
  intro app more; apply more
  intro product more; apply more
  intro member more; apply more
  intro base more; apply more
  intro evenLaw more; apply more
  intro advance more; apply more
  intro terminal more; apply more
  intro leastPrime occurs
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs n m).mp (fun d=>d hm (back app product base evenLaw advance terminal leastPrime occurs hm h)))
theorem subsetBoth : ∀ {m n:Nat}, CleanSmooth n m ↔ m≠0 ∧ subset m n := by
  intro m n
  constructor
  · intro h; exact ⟨h.1,subsetForward h⟩
  · intro h; exact subsetBackward h.1 (subsetToRange h.2)
end Peanlib.SmoothSubsetExact
#print axioms Peanlib.SmoothSubsetExact.subsetForward
#print axioms Peanlib.SmoothSubsetExact.subsetBackward
#print axioms Peanlib.SmoothSubsetExact.subsetBoth
