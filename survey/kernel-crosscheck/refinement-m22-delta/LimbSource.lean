import WordArithmetic
namespace LimbSource
def base : Nat := 2^64
def evalCarry : List Nat → Nat → Nat
  | [],carry => carry
  | a::as,carry => a+base*evalCarry as carry
def value (xs : List Nat) := evalCarry xs 0
/-- Exact loop shape of mag.sum: first paired carrying_add, then
overflowing_add for remaining limbs of the longer left operand. Under
the u64-limb bound, the carry is always boolean. -/
def sum : List Nat → List Nat → Nat → List Nat × Nat
  | [],_,carry => ([],carry)
  | a::as,bs,carry =>
    let z := a+bs.headD 0+carry
    let (ds,c) := sum as bs.tail (z/base)
    (z%base::ds,c)

theorem sum_length (as bs : List Nat) (carry : Nat) : (sum as bs carry).1.length = as.length := by
  induction as generalizing bs carry with
  | nil => rfl
  | cons a as ih => simp [sum,ih]

theorem sum_value (as bs : List Nat) (carry : Nat) (h : bs.length ≤ as.length) :
    evalCarry (sum as bs carry).1 (sum as bs carry).2 = value as+value bs+carry := by
  induction as generalizing bs carry with
  | nil =>
    cases bs with
    | nil => simp [sum,value,evalCarry]
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil =>
      have hh := ih [] ((a+carry)/base) (by simp)
      simp only [sum,List.headD_nil,List.tail_nil,Nat.add_zero,evalCarry,value] at *
      have hm := Nat.mod_add_div (a+carry) base
      unfold base at *
      omega
    | cons b bs =>
      have hb : bs.length ≤ as.length := Nat.le_of_succ_le_succ h
      have hh := ih bs ((a+b+carry)/base) hb
      simp only [sum,List.headD_cons,List.tail_cons,evalCarry,value] at *
      have hm := Nat.mod_add_div (a+b+carry) base
      unfold base at *
      omega

theorem carry_bound (as bs : List Nat) (carry : Nat) (c : carry ≤ 1)
    (ha : ∀ x ∈ as, x < base) (hb : ∀ x ∈ bs, x < base) :
    (sum as bs carry).2 ≤ 1 := by
  induction as generalizing bs carry with
  | nil => exact c
  | cons a as ih =>
    have h1 : a < base := ha _ (by simp)
    have h2 : bs.headD 0 < base := by
      cases bs with
      | nil => decide
      | cons b bs => exact hb _ (by simp)
    have hc : (a+bs.headD 0+carry)/base ≤ 1 := by
      unfold base at *
      omega
    exact ih bs.tail _ hc
      (fun x hx => ha x (by simp [hx]))
      (fun x hx => hb x (List.mem_of_mem_tail hx))

theorem sum_limbs (as bs : List Nat) (carry : Nat) :
    ∀ x ∈ (sum as bs carry).1, x < base := by
  induction as generalizing bs carry with
  | nil => simp [sum]
  | cons a as ih =>
    intro x hx
    simp only [sum,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ _ hx

def appendCarry (digits : List Nat) (carry : Nat) : List Nat :=
  if carry=0 then digits else digits++[1]

theorem eval_append (as bs : List Nat) (carry : Nat) :
    evalCarry (as++bs) carry = evalCarry as (evalCarry bs carry) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [evalCarry,ih]

theorem appendCarry_value (digits : List Nat) (carry : Nat) (h : carry ≤ 1) :
    value (appendCarry digits carry) = evalCarry digits carry := by
  unfold appendCarry
  by_cases hc : carry=0
  · simp [hc,value]
  · have h1 : carry=1 := by omega
    simp [h1,value,eval_append,evalCarry]

/-- Actual add_mag_into chooses longer operand and appends 1 iff carry. -/
def addMag (as bs : List Nat) : List Nat :=
  let q := if as.length ≥ bs.length then sum as bs 0 else sum bs as 0
  appendCarry q.1 q.2

theorem addMag_sound (as bs : List Nat) (ha : ∀ x∈as, x<base) (hb : ∀ x∈bs, x<base) :
    value (addMag as bs) = value as+value bs := by
  unfold addMag
  split
  next h =>
    rw [appendCarry_value _ _ (carry_bound as bs 0 (by decide) ha hb),sum_value as bs 0 h]
    simp
  next h =>
    rw [appendCarry_value _ _ (carry_bound bs as 0 (by decide) hb ha),sum_value bs as 0 (by omega)]
    omega

/-- C++/Rust trim only removes trailing zero limbs (most significant).
Their contribution to the semantic Nat value is zero. -/
theorem trim_zero (xs : List Nat) : value (xs++[0]) = value xs := by
  simp [value,eval_append,evalCarry]

#print axioms sum_length
#print axioms sum_value
#print axioms carry_bound
#print axioms sum_limbs
#print axioms appendCarry_value
#print axioms addMag_sound
#print axioms trim_zero
/-- Literal UInt64 loop model of source sum, zipped low limbs then
remaining high limbs (the absent second operand is zero). -/
def sumWords : List UInt64 → List UInt64 → Bool → List UInt64 × Bool
  | [],_,carry => ([],carry)
  | a::as,bs,carry =>
    let q := RustWord.carryStep a (bs.headD 0) carry
    let r := sumWords as bs.tail q.2
    (q.1::r.1,r.2)
def decode (r : List UInt64 × Bool) : List Nat × Nat :=
  (r.1.map UInt64.toNat, if r.2 then 1 else 0)

theorem source_word_readback (as bs : List UInt64) (c : Bool) :
    decode (sumWords as bs c) =
      sum (as.map UInt64.toNat) (bs.map UInt64.toNat) (if c then 1 else 0) := by
  induction as generalizing bs c with
  | nil => rfl
  | cons a as ih =>
    let b := bs.headD 0
    have hHead : (bs.map UInt64.toNat).headD 0 = b.toNat := by
      cases bs <;> rfl
    have hTail : (bs.map UInt64.toNat).tail = bs.tail.map UInt64.toNat := by
      cases bs <;> rfl
    let q := RustWord.carryStep a b c
    have hLow : q.1.toNat = (a.toNat+b.toNat+(if c then 1 else 0)) % base := RustWord.carryStep_low a b c
    have hCarry : (if q.2 then 1 else 0) = (a.toNat+b.toNat+(if c then 1 else 0))/base :=
      RustWord.carryStep_out a b c
    have hRec := ih bs.tail q.2
    simp only [sumWords,sum,List.map_cons,decode, hHead,hTail]
    change (q.1.toNat :: (sumWords as bs.tail q.2).1.map UInt64.toNat,
      if (sumWords as bs.tail q.2).2 then 1 else 0) = _
    rw [hLow,← hCarry]
    change ((a.toNat+b.toNat+(if c then 1 else 0))%base ::
        (decode (sumWords as bs.tail q.2)).1,(decode (sumWords as bs.tail q.2)).2) = _
    rw [hRec]

#print axioms source_word_readback
def addWords (as bs : List UInt64) : List UInt64 :=
  let r := if as.length ≥ bs.length then sumWords as bs false else sumWords bs as false
  if r.2 then r.1++[1] else r.1

theorem appendWord_readback (r : List UInt64 × Bool) :
    (if r.2 then r.1++[1] else r.1).map UInt64.toNat =
      appendCarry (decode r).1 (decode r).2 := by
  obtain ⟨ds,c⟩ := r
  cases c <;> simp [decode,appendCarry]

theorem addWords_sound (as bs : List UInt64) :
    value ((addWords as bs).map UInt64.toNat) =
      value (as.map UInt64.toNat)+value (bs.map UInt64.toNat) := by
  unfold addWords
  rw [appendWord_readback]
  have ha : ∀ x ∈ as.map UInt64.toNat, x < base := by
    intro x h
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
    exact a.toNat_lt
  have hb : ∀ x ∈ bs.map UInt64.toNat, x < base := by
    intro x h
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp h
    exact b.toNat_lt
  have h := addMag_sound (as.map UInt64.toNat) (bs.map UInt64.toNat) ha hb
  unfold addMag at h
  simp only [List.length_map] at h
  by_cases hc : as.length ≥ bs.length
  · simp only [hc,if_true,source_word_readback] at *
    exact h
  · simp only [hc,if_false,source_word_readback] at *
    exact h

#print axioms appendWord_readback
#print axioms addWords_sound
end LimbSource