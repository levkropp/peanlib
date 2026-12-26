import SmoothExistingReplay
import FactorView
namespace Peanlib.SmoothExact
open Peanlib.ScopeListSum Peanlib.Compare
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
  apply SmoothExistingReplay.exportedNegative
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
  apply SmoothExistingReplay.exportedNegative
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
theorem nonzero : ∀ {n m:Nat}, CleanSmooth n m → m≠0 := by
  intro n m h e
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro law rest
  exact law n m ((smIff app product member base evenLaw advance terminal leastPrime occurs n m).mpr h) e
theorem divisor : ∀ {n m k:Nat}, CleanSmooth n m → k∣m → CleanSmooth n k := by
  intro n m k h hd
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs n k).mp (law n m k ((smIff app product member base evenLaw advance terminal leastPrime occurs n m).mpr h) ((nDvdIff _ _).mpr hd)))
theorem product : ∀ {m1 m2 n:Nat}, CleanSmooth n m1 → CleanSmooth n m2 → CleanSmooth n (m1*m2) := by
  intro m1 m2 n h1 h2
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs n (m1*m2)).mp (law n m1 m2 ((smIff app product member base evenLaw advance terminal leastPrime occurs n m1).mpr h1) ((smIff app product member base evenLaw advance terminal leastPrime occurs n m2).mpr h2)))
theorem ltMem : ∀ {m n:Nat}, 0<m → m<n → CleanSmooth n m := by
  intro m n hm H
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs n m).mp (law n m ((nLtIff _ _).mpr hm) ((nLtIff _ _).mpr H)))
theorem mono : ∀ {N M:Nat}, N≤M → ∀ {m:Nat}, CleanSmooth N m → CleanSmooth M m := by
  intro N M h m H
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs M m).mp (law N M m ((nLeIff _ _).mpr h) ((smIff app product member base evenLaw advance terminal leastPrime occurs N m).mpr H)))
theorem compl : ∀ (N:Nat) {m:Nat}, (¬CleanSmooth N m ∧ m≠0) → N≤m := by
  intro N m h
  apply (nLeIff _ _).mp
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law N m (fun hSm=>h.1 ((smIff app product member base evenLaw advance terminal leastPrime occurs N m).mp hSm)) h.2 deny
theorem powMul : ∀ {p n:Nat}, p≠0 → ∀ e:Nat, CleanSmooth p n → CleanSmooth (p+1) (Nat.pow p e*n) := by
  intro p n hp e H
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs (p+1) (Nat.pow p e*n)).mp (law p n e (Nat.pow p e) hp (powGraphPA app p e) ((smIff app product member base evenLaw advance terminal leastPrime occurs p n).mpr H)))
theorem primeCoprime : ∀ {p n:Nat}, factorPrime p → CleanSmooth p n → Nat.Coprime p n := by
  intro p n hp H
  apply Decidable.byContradiction
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((nCoprimeIff _ _).mp (law p n (primePAFromValue p hp) ((smIff app product member base evenLaw advance terminal leastPrime occurs p n).mpr H)))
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
def filteredFactors (n N:Nat) : List Nat := (cleanPrimeFactorsList n).filter (fun x=>decide (x<N))
abbrev ProdStepPA (a b c d L:Nat) := ∀ i x y, NLt i L → Cell a b i x → Cell c d i y → Cell a b (i+1) (x*y)
abbrev InputPairPA (c d L N:Nat) := ∀ i y, NLt i L → Cell c d i y → NPair (NLt 0 y) (NLt y N)
theorem filteredProduct : ∀ (n N:Nat), CleanSmooth N (prodNat (filteredFactors n N)) := by
  intro n N
  apply Stable.take
  intro deny
  apply SmoothExistingReplay.exportedNegative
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
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored law
  let l := filteredFactors n N
  let f := foldScan Nat.mul l 1
  let g := readNat l
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have step : ProdStepPA a b c d l.length := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
    have ex := cellUnique hx (tf i old)
    have ey := cellUnique hy (tg i old)
    cases ex
    cases ey
    exact tf (i+1) fresh
  have inputPair : InputPairPA c d l.length N := by
    intro i y hi hy
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hy (tg i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have hm := (filterMember (fun x=>decide (x<N)) (cleanPrimeFactorsList n) (readNat l i)).mp (readNatMem l i live)
    have hp := factorPrimeAtMember base evenLaw advance terminal leastPrime hm.1
    have hl : 0<readNat l i := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
    have hb : readNat l i<N := of_decide_eq_true hm.2
    intro reject
    exact reject ((nLtIff _ _).mpr (e.symm ▸ hl)) ((nLtIff _ _).mpr (e.symm ▸ hb))
  have first := tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have last := tf l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have endEq : f l.length=prodNat l := (foldEndMul l 1).trans (Nat.one_mul _)
  rw [endEq] at last
  exact deny ((smIff app product member base evenLaw advance terminal leastPrime occurs N (prodNat l)).mp (law a b c d l.length N (prodNat l) first last step inputPair))
end Peanlib.SmoothExact
#print axioms Peanlib.SmoothExact.bounded
#print axioms Peanlib.SmoothExact.unbounded
#print axioms Peanlib.SmoothExact.nonzero
#print axioms Peanlib.SmoothExact.divisor
#print axioms Peanlib.SmoothExact.product
#print axioms Peanlib.SmoothExact.ltMem
#print axioms Peanlib.SmoothExact.mono
#print axioms Peanlib.SmoothExact.compl
#print axioms Peanlib.SmoothExact.powMul
#print axioms Peanlib.SmoothExact.primeCoprime
#print axioms Peanlib.SmoothExact.filteredProduct

