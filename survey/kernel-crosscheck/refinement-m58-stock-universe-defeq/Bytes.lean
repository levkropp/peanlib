import Lean
namespace CanonicalJson

-- Byte model: arbitrary numeric byte lists; valid Rust UTF-8 is a subset.
def special (c : Nat) : Bool :=
  decide (c < 32 ∨ c = 34 ∨ c = 92)

def hex (c : Nat) : Nat := if c < 10 then 48+c else 87+c

def unhex (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c < 58 then some (c-48)
  else if 97 ≤ c ∧ c < 103 then some (c-87)
  else none

def escapeByte (c : Nat) : List Nat :=
  if c = 34 then [92,34]
  else if c = 92 then [92,92]
  else if c = 10 then [92,110]
  else if c = 13 then [92,114]
  else if c < 32 then [92,117,48,48,hex (c / 16),hex (c % 16)]
  else [c]

def escape (xs : List Nat) : List Nat := xs.flatMap escapeByte

def quoted (xs : List Nat) : List Nat := [34] ++ escape xs ++ [34]

def unescapeOne : List Nat → Option (Nat × List Nat)
  | 92::34::rest => some (34,rest)
  | 92::92::rest => some (92,rest)
  | 92::110::rest => some (10,rest)
  | 92::114::rest => some (13,rest)
  | 92::117::48::48::a::b::rest => do
      let hi ← unhex a
      let lo ← unhex b
      some (16*hi+lo,rest)
  | c::rest => if special c then none else some (c,rest)
  | [] => none

theorem unhex_hex (n : Nat) (h : n < 16) : unhex (hex n) = some n := by
  by_cases ht : n < 10
  · have hh : 48 ≤ 48+n ∧ 48+n < 58 := by omega
    simp [hex,unhex,ht,hh]
  · have h1 : ¬(48 ≤ 87+n ∧ 87+n < 58) := by omega
    have h2 : 97 ≤ 87+n ∧ 87+n < 103 := by omega
    simp [hex,unhex,ht,h1,h2]

theorem unescapeOne_append (c : Nat) (rest : List Nat) :
    unescapeOne (escapeByte c ++ rest) = some (c,rest) := by
  by_cases h34 : c = 34
  · simp [escapeByte,h34,unescapeOne]
  by_cases h92 : c = 92
  · simp [escapeByte,h34,h92,unescapeOne]
  by_cases h10 : c = 10
  · simp [escapeByte,h34,h92,h10,unescapeOne]
  by_cases h13 : c = 13
  · simp [escapeByte,h34,h92,h10,h13,unescapeOne]
  by_cases hc : c < 32
  · have hhi : c/16 < 16 := by omega
    have hlo : c%16 < 16 := by omega
    have val : 16*(c/16)+c%16=c := by omega
    simp [escapeByte,h34,h92,h10,h13,hc,unescapeOne,unhex_hex _ hhi,unhex_hex _ hlo,val]
  · have ns : special c = false := by simp [special,hc,h34,h92]
    simp only [escapeByte,h34,h92,h10,h13,hc,if_false,List.singleton_append]
    unfold unescapeOne
    split <;> simp_all

theorem escapeByte_nonempty (c : Nat) : escapeByte c ≠ [] := by
  by_cases h34 : c = 34 <;> by_cases h92 : c = 92 <;> by_cases h10 : c = 10 <;> by_cases h13 : c = 13 <;> by_cases hc : c < 32 <;> simp [escapeByte,h34,h92,h10,h13,hc]

theorem escape_cons (c : Nat) (xs : List Nat) :
    escape (c::xs) = escapeByte c ++ escape xs := rfl

theorem escape_eq_nil {xs : List Nat} (h : escape xs = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    have h' : escapeByte c ++ escape cs = [] := h
    exact False.elim (escapeByte_nonempty c (List.append_eq_nil_iff.mp h').1)

theorem escape_injective {xs ys : List Nat} (h : escape xs = escape ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (escape_eq_nil h.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (escapeByte_nonempty x (List.append_eq_nil_iff.mp h).1)
    | cons y ys =>
      have h' := congrArg unescapeOne h
      rw [escape_cons,escape_cons,unescapeOne_append,unescapeOne_append] at h'
      obtain ⟨xy,t⟩ := Prod.mk.inj (Option.some.inj h')
      rw [xy,ih t]

theorem quoted_injective {xs ys : List Nat} (h : quoted xs = quoted ys) : xs = ys := by
  unfold quoted at h
  have h' : escape xs ++ [34] = escape ys ++ [34] := by simpa using h
  exact escape_injective (List.append_cancel_right h')

theorem escape_ascii_special (c : Nat) (h : special c = true) : c < 128 := by
  simp only [special,decide_eq_true_eq] at h
  omega

theorem escape_nonascii (c : Nat) (h : 128 ≤ c) : escapeByte c = [c] := by
  have h34 : c ≠ 34 := by omega
  have h92 : c ≠ 92 := by omega
  have h10 : c ≠ 10 := by omega
  have h13 : c ≠ 13 := by omega
  have hc : ¬c < 32 := by omega
  simp [escapeByte,h34,h92,h10,h13,hc]

theorem ordinary_byte (c : Nat) (h : special c = false) : escapeByte c = [c] := by
  simp only [special,decide_eq_false_iff_not] at h
  have h34 : c ≠ 34 := by omega
  have h92 : c ≠ 92 := by omega
  have h10 : c ≠ 10 := by omega
  have h13 : c ≠ 13 := by omega
  have hc : ¬c < 32 := by omega
  simp [escapeByte,h34,h92,h10,h13,hc]

theorem plain_run (xs : List Nat) (h : ∀ c ∈ xs, special c = false) :
    escape xs = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp [escape_cons,ordinary_byte c (h c (by simp)),ih (fun b hb => h b (by simp [hb]))]

/-- Operational model of the Rust escape byte-position/prefix-copy loop.
Each step finds the first special ASCII byte and copies the preceding run.
This exactly equals the bytewise specification, regardless of run boundaries. -/
inductive ChunkEscape : List Nat → List Nat → Prop
  | done : (∀ c ∈ xs, special c = false) → ChunkEscape xs xs
  | step :
      (∀ b ∈ pre, special b = false) →
      special c = true →
      ChunkEscape rest out →
      ChunkEscape (pre ++ c::rest) (pre ++ escapeByte c ++ out)

theorem chunk_escape_correct {xs ys : List Nat} (h : ChunkEscape xs ys) :
    ys = escape xs := by
  induction h with
  | done hp => exact (plain_run _ hp).symm
  | @step pre c rest out hp _ _ ih =>
    rw [ih]
    have eqn : escape (pre ++ c::rest) = escape pre ++ escape (c::rest) := List.flatMap_append
    rw [eqn,plain_run pre hp,escape_cons,List.append_assoc]

#print axioms unescapeOne_append
#print axioms escape_injective
#print axioms quoted_injective
#print axioms escape_nonascii
#print axioms chunk_escape_correct
end CanonicalJson

