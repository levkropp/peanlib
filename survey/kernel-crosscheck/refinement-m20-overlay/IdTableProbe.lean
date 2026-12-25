import Lean
namespace IdTableProbe
structure Slot where
  idPlusOne : Nat
  hash : Nat
deriving DecidableEq, Repr
inductive Decision where
  | found (id : Nat)
  | vacant (index : Nat)
deriving DecidableEq
/-- Source home/next mask on a power-of-two table. -/
def masked (x bits : Nat) : Nat := x &&& (2^bits-1)
theorem masked_bound (x bits : Nat) : masked x bits < 2^bits := by
  unfold masked
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem encoded_id_roundtrip (id : Nat) (h : id < 4294967295) :
    id+1 ≠ 0 ∧ id+1 < 4294967296 ∧ id+1-1=id := by omega
/-- Bounded reference of actual source find_or_vacant. A semantic descriptor
    equality check is required even if hash collides. A hole returns its
    index rather than inventing an id. -/
def probe [DecidableEq D] (arena : List D) (slots : List Slot)
    (bits requestedHash : Nat) (requested : D) (fuel i : Nat) :
    Option Decision :=
  match fuel with
  | 0 => none
  | n+1 => do
    let s ← slots[i]?
    if s.idPlusOne=0 then some (.vacant i)
    else if s.hash=requestedHash ∧ arena[s.idPlusOne-1]?=some requested then
      some (.found (s.idPlusOne-1))
    else probe arena slots bits requestedHash requested n (masked (i+1) bits)
theorem probe_found [DecidableEq D] (arena : List D) (slots : List Slot)
    (bits hash : Nat) (requested : D) (fuel i id : Nat)
    (h : probe arena slots bits hash requested fuel i = some (.found id)) :
    arena[id]?=some requested := by
  induction fuel generalizing i with
  | zero => simp [probe] at h
  | succ n ih =>
    simp only [probe] at h
    cases hs : slots[i]? with
    | none => simp [hs] at h
    | some s =>
      by_cases empty : s.idPlusOne=0
      · simp [hs,empty] at h
      · by_cases same : s.hash=hash ∧ arena[s.idPlusOne-1]?=some requested
        · simp [hs,empty,same] at h; subst id; exact same.2
        · simp [hs,empty,same] at h; exact ih _ h
theorem probe_vacant [DecidableEq D] (arena : List D) (slots : List Slot)
    (bits hash : Nat) (requested : D) (fuel i slot : Nat)
    (h : probe arena slots bits hash requested fuel i = some (.vacant slot)) :
    ∃ s, slots[slot]?=some s ∧ s.idPlusOne=0 := by
  induction fuel generalizing i with
  | zero => simp [probe] at h
  | succ n ih =>
    simp only [probe] at h
    cases hs : slots[i]? with
    | none => simp [hs] at h
    | some s =>
      by_cases empty : s.idPlusOne=0
      · simp [hs,empty] at h; subst slot; exact ⟨s,hs,empty⟩
      · by_cases same : s.hash=hash ∧ arena[s.idPlusOne-1]?=some requested
        · simp [hs,empty,same] at h
        · simp [hs,empty,same] at h; exact ih _ h
end IdTableProbe
#print axioms IdTableProbe.masked_bound
#print axioms IdTableProbe.encoded_id_roundtrip
#print axioms IdTableProbe.probe_found
#print axioms IdTableProbe.probe_vacant

