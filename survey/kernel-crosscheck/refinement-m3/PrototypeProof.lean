import Prototype
namespace KernelLevels.SourceGuard.Extracted.Prototype

def decodeTree (read : Nat → Option Row) : Nat → Nat → Option Level
  | 0, _ => none
  | f+1,i => do
    let row ← read i
    match row.kind with
    | .hole => none
    | .zero => some .zero
    | .succ => return .succ (← decodeTree read f row.a.toNat)
    | .max => return .max (← decodeTree read f row.a.toNat) (← decodeTree read f row.b.toNat)
    | .imax => return .imax (← decodeTree read f row.a.toNat) (← decodeTree read f row.b.toNat)
    | .param => return .param row.a.toNat
    | .mvar => return .mvar row.a.toNat

theorem checkedZero_exact (read : Nat → Option Row) (fuel i : Nat) :
    checkedZero read fuel i = (decodeTree read fuel i).map normalizesToZero := by
  induction fuel generalizing i with
  | zero => rfl
  | succ f ih =>
    rw [checkedZero,decodeTree]
    cases h : read i with
    | none => simp
    | some row =>
      cases hk : row.kind <;> simp [hk,ih,normalizesToZero]
      case succ =>
        cases decodeTree read f row.a.toNat <;> rfl
      case max =>
        cases decodeTree read f row.a.toNat <;> cases decodeTree read f row.b.toNat <;> rfl
      case imax =>
        cases decodeTree read f row.a.toNat <;> cases decodeTree read f row.b.toNat <;> rfl

/-- A full non-hole finite-tree representation of actual successful reads. -/
inductive ValidRead (read : Nat → Option Row) : Nat → Level → Prop
  | zero : read i = some row → row.kind = .zero → ValidRead read i .zero
  | succ : read i = some row → row.kind = .succ → ValidRead read row.a.toNat l → ValidRead read i (.succ l)
  | max : read i = some row → row.kind = .max → ValidRead read row.a.toNat a → ValidRead read row.b.toNat b → ValidRead read i (.max a b)
  | imax : read i = some row → row.kind = .imax → ValidRead read row.a.toNat a → ValidRead read row.b.toNat b → ValidRead read i (.imax a b)
  | param : read i = some row → row.kind = .param → ValidRead read i (.param row.a.toNat)
  | mvar : read i = some row → row.kind = .mvar → ValidRead read i (.mvar row.a.toNat)

theorem decodeTree_valid {read : Nat → Option Row} (h : decodeTree read f i = some l) : ValidRead read i l := by
  induction f generalizing i l with
  | zero => simp [decodeTree] at h
  | succ f ih =>
    rw [decodeTree] at h
    cases hr : read i with
    | none => simp [hr] at h
    | some row =>
      cases hk : row.kind with
      | hole => simp [hr,hk] at h
      | zero => simp [hr,hk] at h; subst l; exact .zero hr hk
      | param => simp [hr,hk] at h; subst l; exact .param hr hk
      | mvar => simp [hr,hk] at h; subst l; exact .mvar hr hk
      | succ =>
        cases ha : decodeTree read f row.a.toNat with
        | none => simp [hr,hk,ha] at h
        | some a => simp [hr,hk,ha] at h; subst l; exact .succ hr hk (ih ha)
      | max =>
        cases ha : decodeTree read f row.a.toNat with
        | none => simp [hr,hk,ha] at h
        | some a =>
          cases hb : decodeTree read f row.b.toNat with
          | none => simp [hr,hk,ha,hb] at h
          | some b => simp [hr,hk,ha,hb] at h; subst l; exact .max hr hk (ih ha) (ih hb)
      | imax =>
        cases ha : decodeTree read f row.a.toNat with
        | none => simp [hr,hk,ha] at h
        | some a =>
          cases hb : decodeTree read f row.b.toNat with
          | none => simp [hr,hk,ha,hb] at h
          | some b => simp [hr,hk,ha,hb] at h; subst l; exact .imax hr hk (ih ha) (ih hb)

theorem checkedZero_sound {read : Nat → Option Row} (h : checkedZero read f i = some true) :
    ∃ l, ValidRead read i l ∧ (∀ ρ : Values, l.eval ρ = 0) := by
  rw [checkedZero_exact] at h
  cases hl : decodeTree read f i with
  | none => simp [hl] at h
  | some l =>
    simp [hl] at h
    exact ⟨l, decodeTree_valid hl, (theoremUniverseGuard_iff l).mp h⟩

/-- The actual prototype replacement condition implies one complete valid
    finite tree under bounded reads and that level is zero in every valuation. -/
theorem integrated_gate_sound (h : theoremGate s n i = true) :
    ∃ l, ValidRead (readBounded s n) i l ∧ (∀ ρ : Values, l.eval ρ = 0) := by
  simp [theoremGate] at h
  exact checkedZero_sound h

/-- A snapshot with the same concrete read function cannot represent two trees at one ID. -/
theorem validRead_unique {read : Nat → Option Row} (h : ValidRead read i l) (h' : ValidRead read i m) : l = m := by
  induction h generalizing m with
  | zero hr hk => cases h' <;> simp_all
  | param hr hk => cases h' <;> simp_all
  | mvar hr hk => cases h' <;> simp_all
  | succ hr hk ha iha => cases h' <;> simp_all; exact iha (by assumption)
  | max hr hk ha hb iha ihb => cases h' <;> simp_all; exact ⟨iha (by assumption), ihb (by assumption)⟩
  | imax hr hk ha hb iha ihb => cases h' <;> simp_all; exact ⟨iha (by assumption), ihb (by assumption)⟩

/-- Given independently established intended-level identity for the same snapshot,
    the integrated guard guarantees zero for that very level, not merely an existential tree. -/
theorem integrated_intended_guard_sound (h : theoremGate s n i = true)
    (intended : ValidRead (readBounded s n) i l) : ∀ ρ : Values, l.eval ρ = 0 := by
  obtain ⟨m,hm,hz⟩ := integrated_gate_sound h
  rw [validRead_unique intended hm]
  exact hz

#print axioms validRead_unique
#print axioms integrated_intended_guard_sound
#print axioms checkedZero_exact
#print axioms decodeTree_valid
#print axioms checkedZero_sound
#print axioms integrated_gate_sound
end KernelLevels.SourceGuard.Extracted.Prototype