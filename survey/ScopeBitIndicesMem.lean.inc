namespace Peanlib.ScopeListSum

def cleanTestBit (n i : Nat) : Bool := cleanLand 1 (n>>>i) !=0

abbrev BitSuccInj := ∀ x y : Nat, x+1=y+1 → x=y
abbrev BitSuccNonzero := ∀ x : Nat, 0≠x+1

theorem shiftRightSwap (n i : Nat) : n>>>(i+1)=(n>>>1)>>>i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/2) ih

theorem shiftRightZeroClean (i : Nat) : 0>>>i=0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/2) ih

theorem cleanTestBitZero (i : Nat) : cleanTestBit 0 i=false := by
  unfold cleanTestBit
  rw [shiftRightZeroClean]
  rfl

theorem cleanTestBitSucc (n i : Nat) : cleanTestBit n (i+1)=cleanTestBit (n>>>1) i :=
  congrArg (fun x=>cleanLand 1 x !=0) (shiftRightSwap n i)

theorem memMapSuccForward {l : List Nat} {i : Nat} (h:i∈l) : i+1∈l.map (·+1) := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail (y+1) ih

theorem memMapSuccBackward (inj : BitSuccInj) {l : List Nat} {i : Nat} (h:i+1∈l.map (·+1)) : i∈l := by
  obtain ⟨j,hj,e⟩ := bitMapOrigin l h
  exact Eq.mpr (congrArg (fun x=>x∈l) (inj i j e)) hj

theorem zeroNotMemMapSucc (nz : BitSuccNonzero) (l : List Nat) : 0∉l.map (·+1) := by
  intro h
  obtain ⟨j,_,e⟩ := bitMapOrigin l h
  exact nz j e

theorem memBitIndicesValue (inj : BitSuccInj) (nz : BitSuccNonzero) (n i : Nat) :
    i∈cleanBitIndices n ↔ cleanTestBit n i=true := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases h : n=0
    · cases h
      rw [bitIndicesZeroClean,cleanTestBitZero]
      constructor
      · intro h; cases h
      · intro h; cases h
    · let q := n>>>1
      have small : q<n := digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h)
      have step := bitIndicesStepClean n h
      cases i with
      | zero =>
        change 0∈cleanBitIndices n ↔ (cleanLand 1 n != 0)=true
        cases low : (cleanLand 1 n !=0) with
        | false =>
          rw [low] at step
          have eq : cleanBitIndices n=(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm; exact False.elim (zeroNotMemMapSucc nz _ hm)
          · intro hm; cases hm
        | true =>
          rw [low] at step
          have eq : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm; rfl
          · intro _; exact List.Mem.head _
      | succ i =>
        rw [cleanTestBitSucc]
        have prev := ih q small i
        cases low : (cleanLand 1 n !=0) with
        | false =>
          rw [low] at step
          have eq : cleanBitIndices n=(cleanBitIndices q).map (·+1) := step
          rw [eq]
          exact ⟨fun h=>prev.mp (memMapSuccBackward inj h),fun h=>memMapSuccForward (prev.mpr h)⟩
        | true =>
          rw [low] at step
          have eq : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm
            cases hm with
            | tail _ ht => exact prev.mp (memMapSuccBackward inj ht)
          · intro hb
            exact List.Mem.tail 0 (memMapSuccForward (prev.mpr hb))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def cleanMemDec (x : Nat) (l : List Nat) : Decidable (x∈l) :=
  match l with
  | [] => isFalse (fun h=>by cases h)
  | y::l =>
    if e : x=y then isTrue (Eq.mpr (congrArg (fun t=>t∈y::l) e) (List.Mem.head l))
    else
      match cleanMemDec x l with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun m=>by cases m with
                             | head => exact e rfl
                             | tail _ m => exact h m)

end Peanlib.ScopeListSum
