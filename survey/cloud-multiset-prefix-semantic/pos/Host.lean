import Replay
import Mathlib.Data.Multiset.Count
namespace Peanlib.CloudMultisetPrefix
universe u
set_option linter.unusedVariables false
def bit {α : Type u} (p : α → Prop) [DecidablePred p] (b : α) : Nat := if p b then 1 else 0
def tailCount {α : Type u} (p : α → Prop) [DecidablePred p] (s : Multiset α) : Nat := Multiset.countP p s
-- The source computation is inspected on every list representative, not
-- by an extensionality axiom or an assumption of the source theorem.
theorem realize {α : Type u} (p : α → Prop) [DecidablePred p] (a : α) (s : Multiset α) :
    Multiset.countP p (a ::ₘ s) = bit p a + tailCount p s := by
  induction s using Quot.inductionOn with
  | _ l =>
    change List.countP (fun b => decide (p b)) (a :: l) =
      bit p a + List.countP (fun b => decide (p b)) l
    rw [List.countP_cons]
    unfold bit
    by_cases h : p a
    · rw [if_pos h, decide_eq_true h]
      exact Nat.add_comm _ _
    · rw [if_neg h, decide_eq_false h]
      exact Nat.add_comm _ _
def markTrue : ULift.{u} Bool := ⟨true⟩
def markFalse : ULift.{u} Bool := ⟨false⟩
instance : DecidableEq (ULift.{u} Bool) := fun x y => if h : x.down = y.down then isTrue (by cases x; cases y; cases h; rfl) else isFalse (fun e => h (congrArg ULift.down e))
def sample (n : Nat) : Multiset (ULift.{u} Bool) := (List.replicate n markTrue : List (ULift.{u} Bool))
def marker (x : ULift.{u} Bool) : Prop := markTrue = x
instance (x : ULift.{u} Bool) : Decidable (marker x) := inferInstanceAs (Decidable (markTrue = x))
theorem sampleTail (n : Nat) : tailCount marker (sample.{u} n) = n := by
  change List.countP (fun b => decide (marker b)) (List.replicate n markTrue) = n
  rw [List.countP_replicate]
  rfl
theorem bitTrue : bit marker markTrue.{u} = 1 := rfl
theorem bitFalse : bit marker markFalse.{u} = 0 := rfl

-- Closed first-order natural-number propositions, one for each source
-- shape. For the general laws every finite marking bit is represented.
def CodedPos : Prop := ∀ n : Nat, 1 + n = n + 1
def CodedNeg : Prop := ∀ n : Nat, 0 + n = n
def CodedAdd : Prop := ∀ n b : Nat, b ≤ 1 → b + n = n + b
def CodedBound : Prop := ∀ n b : Nat, b ≤ 1 → n ≤ b + n
def RawPos : Prop := ∀ {α : Type u} {p : α → Prop} [DecidablePred p] {a : α} (s : Multiset α),
  p a → Multiset.countP p (a ::ₘ s) = Multiset.countP p s + 1
def RawNeg : Prop := ∀ {α : Type u} {p : α → Prop} [DecidablePred p] {a : α} (s : Multiset α),
  ¬ p a → Multiset.countP p (a ::ₘ s) = Multiset.countP p s
def RawAdd : Prop := ∀ {α : Type u} (p : α → Prop) [DecidablePred p] (b : α) (s : Multiset α),
  Multiset.countP p (b ::ₘ s) = Multiset.countP p s + if p b then 1 else 0
def RawSelf : Prop := ∀ {α : Type u} [DecidableEq α] (a : α) (s : Multiset α),
  Multiset.count a (a ::ₘ s) = Multiset.count a s + 1
def RawNe : Prop := ∀ {α : Type u} [DecidableEq α] {a b : α}, a ≠ b → ∀ s : Multiset α,
  Multiset.count a (b ::ₘ s) = Multiset.count a s
def RawCount : Prop := ∀ {α : Type u} [DecidableEq α] (a b : α) (s : Multiset α),
  Multiset.count a (b ::ₘ s) = Multiset.count a s + if a = b then 1 else 0
def RawBound : Prop := ∀ {α : Type u} [DecidableEq α] (a b : α) (s : Multiset α),
  Multiset.count a s ≤ Multiset.count a (b ::ₘ s)

theorem bitLe {α : Type u} (p : α → Prop) [DecidablePred p] (b : α) : bit p b ≤ 1 := by
  unfold bit
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

-- The universal finite observation code is realizable over Bool: one
-- marking symbol, arbitrary n true elements as the tail, and either bit.
theorem bitCases {b : Nat} (h : b ≤ 1) : b = 0 ∨ b = 1 := by
  cases b with
  | zero => exact Or.inl rfl
  | succ b =>
    have hb : b ≤ 0 := Nat.le_of_succ_le_succ h
    exact Or.inr (congrArg Nat.succ (Nat.eq_zero_of_le_zero hb))

-- Actual full source propositions and both directions.
theorem posToRaw (h : CodedPos) : RawPos.{u} := by
  intro α p inst a s ha
  have e := realize p a s
  unfold bit tailCount at e
  rw [if_pos ha] at e
  exact e.trans (h _)
theorem rawToPos (h : RawPos.{u}) : CodedPos := by
  intro n
  have e := realize marker markTrue (sample.{u} n)
  rw [bitTrue, sampleTail] at e
  have raw := h (p := marker) (a := markTrue) (sample.{u} n) rfl
  change _ = tailCount marker (sample.{u} n) + 1 at raw
  rw [sampleTail] at raw
  exact e.symm.trans raw

theorem negToRaw (h : CodedNeg) : RawNeg.{u} := by
  intro α p inst a s ha
  have e := realize p a s
  unfold bit tailCount at e
  rw [if_neg ha] at e
  exact e.trans (h _)
theorem rawToNeg (h : RawNeg.{u}) : CodedNeg := by
  intro n
  have e := realize marker markFalse (sample.{u} n)
  rw [bitFalse, sampleTail] at e
  have raw := h (p := marker) (a := markFalse) (sample.{u} n) (fun he => Bool.noConfusion (congrArg ULift.down he))
  change _ = tailCount marker (sample.{u} n) at raw
  rw [sampleTail] at raw
  exact e.symm.trans raw

theorem addToRaw (h : CodedAdd) : RawAdd.{u} := by
  intro α p inst b s
  exact (realize p b s).trans (h _ _ (bitLe p b))
theorem rawToAdd (h : RawAdd.{u}) : CodedAdd := by
  intro n b hb
  cases bitCases hb with
  | inl hz =>
    subst b
    have e := realize marker markFalse (sample.{u} n)
    rw [bitFalse, sampleTail] at e
    have raw := h marker markFalse (sample.{u} n)
    change _ = tailCount marker (sample.{u} n) + bit marker markFalse at raw
    rw [sampleTail, bitFalse] at raw
    exact e.symm.trans raw
  | inr ho =>
    subst b
    have e := realize marker markTrue (sample.{u} n)
    rw [bitTrue, sampleTail] at e
    have raw := h marker markTrue (sample.{u} n)
    change _ = tailCount marker (sample.{u} n) + bit marker markTrue at raw
    rw [sampleTail, bitTrue] at raw
    exact e.symm.trans raw

theorem selfToRaw (h : CodedPos) : RawSelf.{u} := by
  intro α inst a s
  exact posToRaw h (p := fun b => a = b) (a := a) s rfl
theorem rawToSelf (h : RawSelf.{u}) : CodedPos := by
  intro n
  have e := realize marker markTrue (sample.{u} n)
  rw [bitTrue, sampleTail] at e
  have raw := h markTrue (sample.{u} n)
  change Multiset.countP marker (markTrue ::ₘ sample.{u} n) = tailCount marker (sample.{u} n) + 1 at raw
  rw [sampleTail] at raw
  exact e.symm.trans raw
theorem neToRaw (h : CodedNeg) : RawNe.{u} := by
  intro α inst a b hn s
  exact negToRaw h (p := fun b => a = b) (a := b) s hn
theorem rawToNe (h : RawNe.{u}) : CodedNeg := by
  intro n
  have e := realize marker markFalse (sample.{u} n)
  rw [bitFalse, sampleTail] at e
  have raw := h (a := markTrue) (b := markFalse) (fun he => Bool.noConfusion (congrArg ULift.down he)) (sample.{u} n)
  change Multiset.countP marker (markFalse ::ₘ sample.{u} n) = tailCount marker (sample.{u} n) at raw
  rw [sampleTail] at raw
  exact e.symm.trans raw

theorem countToRaw (h : CodedAdd) : RawCount.{u} := by
  intro α inst a b s
  exact addToRaw h (fun x => a = x) b s
theorem rawToCount (h : RawCount.{u}) : CodedAdd := by
  intro n b hb
  cases bitCases hb with
  | inl hz =>
    subst b
    have e := realize marker markFalse (sample.{u} n)
    rw [bitFalse, sampleTail] at e
    have raw := h markTrue markFalse (sample.{u} n)
    change Multiset.countP marker (markFalse ::ₘ sample.{u} n) = tailCount marker (sample.{u} n) + bit marker markFalse at raw
    rw [sampleTail, bitFalse] at raw
    exact e.symm.trans raw
  | inr ho =>
    subst b
    have e := realize marker markTrue (sample.{u} n)
    rw [bitTrue, sampleTail] at e
    have raw := h markTrue markTrue (sample.{u} n)
    change Multiset.countP marker (markTrue ::ₘ sample.{u} n) = tailCount marker (sample.{u} n) + bit marker markTrue at raw
    rw [sampleTail, bitTrue] at raw
    exact e.symm.trans raw

theorem boundToRaw (h : CodedBound) : RawBound.{u} := by
  intro α inst a b s
  have e := realize (a = ·) b s
  change tailCount (a = ·) s ≤ Multiset.countP (a = ·) (b ::ₘ s)
  rw [e]
  exact h _ _ (bitLe (a = ·) b)
theorem rawToBound (h : RawBound.{u}) : CodedBound := by
  intro n b hb
  cases bitCases hb with
  | inl hz =>
    subst b
    have e := realize marker markFalse (sample.{u} n)
    rw [bitFalse, sampleTail] at e
    have raw := h markTrue markFalse (sample.{u} n)
    change tailCount marker (sample.{u} n) ≤ Multiset.countP marker (markFalse ::ₘ sample.{u} n) at raw
    rw [sampleTail, e] at raw
    exact raw
  | inr ho =>
    subst b
    have e := realize marker markTrue (sample.{u} n)
    rw [bitTrue, sampleTail] at e
    have raw := h markTrue markTrue (sample.{u} n)
    change tailCount marker (sample.{u} n) ≤ Multiset.countP marker (markTrue ::ₘ sample.{u} n) at raw
    rw [sampleTail, e] at raw
    exact raw
-- Constructive extraction of the actual stock PA negative interpretation.
theorem codedPos : CodedPos := by
  intro n
  exact Decidable.byContradiction (fun h => Replay.exportedNegative n 1 (fun eq _ => h eq))
theorem codedNeg : CodedNeg := by
  intro n
  exact Decidable.byContradiction (fun h => Replay.exportedNegative n 0 (fun eq _ => h eq))
theorem codedAdd : CodedAdd := by
  intro n b hb
  exact Decidable.byContradiction (fun h => Replay.exportedNegative n b (fun eq _ => h eq))
theorem codedBound : CodedBound := by
  intro n b hb
  apply Decidable.byContradiction
  intro hn
  exact Replay.exportedNegative n b (fun _ le => le (fun k e => hn (Nat.le.intro e)))

theorem equivPos : RawPos.{u} ↔ CodedPos := ⟨rawToPos, posToRaw⟩
theorem sourceProofPos : RawPos.{u} := posToRaw codedPos
theorem equivNeg : RawNeg.{u} ↔ CodedNeg := ⟨rawToNeg, negToRaw⟩
theorem sourceProofNeg : RawNeg.{u} := negToRaw codedNeg
theorem equivAdd : RawAdd.{u} ↔ CodedAdd := ⟨rawToAdd, addToRaw⟩
theorem sourceProofAdd : RawAdd.{u} := addToRaw codedAdd
theorem equivSelf : RawSelf.{u} ↔ CodedPos := ⟨rawToSelf, selfToRaw⟩
theorem sourceProofSelf : RawSelf.{u} := selfToRaw codedPos
theorem equivNe : RawNe.{u} ↔ CodedNeg := ⟨rawToNe, neToRaw⟩
theorem sourceProofNe : RawNe.{u} := neToRaw codedNeg
theorem equivCount : RawCount.{u} ↔ CodedAdd := ⟨rawToCount, countToRaw⟩
theorem sourceProofCount : RawCount.{u} := countToRaw codedAdd
theorem equivBound : RawBound.{u} ↔ CodedBound := ⟨rawToBound, boundToRaw⟩
theorem sourceProofBound : RawBound.{u} := boundToRaw codedBound
end Peanlib.CloudMultisetPrefix
