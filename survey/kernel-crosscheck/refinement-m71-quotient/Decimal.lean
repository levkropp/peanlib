import Lean
namespace CanonicalJson

/-- Rust u64 loop written as its mathematical recurrence: repeated division
by ten, filling the fixed digit buffer from the right. -/
def digits (n : Nat) : List Nat :=
  if n < 10 then [n] else digits (n / 10) ++ [n % 10]
termination_by n
decreasing_by omega

def evalDigits (xs : List Nat) : Nat := xs.foldl (fun a d => 10*a+d) 0

theorem evalDigits_append_digit (xs : List Nat) (d : Nat) :
    evalDigits (xs ++ [d]) = 10 * evalDigits xs + d := by
  simp [evalDigits,List.foldl_append]

theorem digits_eval (n : Nat) : evalDigits (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · simp [evalDigits]
    · rename_i hn
      have hd : n/10 < n := by omega
      rw [evalDigits_append_digit,ih _ hd]
      omega

theorem digits_nonempty (n : Nat) : digits n ≠ [] := by
  rw [digits]
  split <;> simp

theorem digits_bounded (n : Nat) : ∀ d ∈ digits n, d < 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · intro d hd
      simp at hd
      subst d
      assumption
    · rename_i hn
      have hlt : n/10 < n := by omega
      intro d hd
      simp only [List.mem_append,List.mem_singleton] at hd
      rcases hd with h | h
      · exact ih _ hlt _ h
      · omega

theorem digits_len_bound (n k : Nat) (hk : 0 < k) (hn : n < 10^k) :
    (digits n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [digits]
    split
    · simp
    · rename_i hbig
      cases k with
      | zero => simp at hn; omega
      | succ k =>
        have hdiv : n/10 < 10^(k+1) := by
          apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
          simpa [Nat.pow_succ] using hn
        have hh := ih (n/10) (by omega) hdiv
        simp [List.length_append]
        omega

theorem u64_buffer_sufficient (n : Nat) (h : n < 2^64) :
    (digits n).length ≤ 20 := by
  apply digits_len_bound n 20 (by decide)
  have bound : 2^64 < 10^20 := by decide
  omega

def decimal (n : Nat) : List Nat := (digits n).map (fun d => 48+d)

def isDigit (b : Nat) : Bool := decide (48 ≤ b ∧ b < 58)

def parseDecimal (bs : List Nat) : Nat := evalDigits (bs.map (fun b => b-48))

theorem decimal_eval (n : Nat) : parseDecimal (decimal n) = n := by
  simp only [parseDecimal,decimal,List.map_map]
  have hm : List.map ((fun b => b-48) ∘ (fun d => 48+d)) (digits n) = digits n := by
    induction digits n with
    | nil => rfl
    | cons d ds ih =>
      simp [Function.comp_def,ih]
  rw [hm, digits_eval]

theorem decimal_injective {a b : Nat} (h : decimal a = decimal b) : a=b := by
  have e := congrArg parseDecimal h
  simpa only [decimal_eval] using e

theorem decimal_nonempty (n : Nat) : decimal n ≠ [] := by
  intro h
  apply digits_nonempty n
  simpa [decimal] using h

theorem decimal_is_digit (n : Nat) : ∀ c ∈ decimal n, isDigit c = true := by
  intro c hc
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp hc
  subst c
  have h := digits_bounded n d hd
  simp [isDigit]
  omega

#print axioms digits_eval
#print axioms u64_buffer_sufficient
#print axioms decimal_eval
#print axioms decimal_injective
#print axioms decimal_is_digit
end CanonicalJson

