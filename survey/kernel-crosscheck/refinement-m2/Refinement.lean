import Extracted
namespace KernelLevels.SourceGuard.Extracted

def viewStore (s : Arena) : Store := fun i => (getView s i).getD .zero

theorem run_refines (h : runZero fuel s i = some v) : ReturnsZero (viewStore s) i v := by
  induction fuel generalizing i v with
  | zero => simp [runZero] at h
  | succ f ih =>
    rw [runZero] at h
    cases hv : getView s i with
    | none => rw [hv] at h; contradiction
    | some w =>
      rw [hv] at h
      have he : viewStore s i = w := by simp [viewStore,hv]
      cases w with
      | zero => simp at h; subst v; exact .zero he
      | succ a => simp at h; subst v; exact .succ he
      | param n => simp at h; subst v; exact .param he
      | mvar n => simp at h; subst v; exact .mvar he
      | imax a b => exact .imax he (ih h)
      | max a b =>
        cases ha : runZero f s a with
        | none => simp [ha] at h
        | some r =>
          cases r
          · simp [ha] at h; subst v; exact .maxFalse he (ih ha)
          · simp [ha] at h; exact .maxTrue he (ih ha) (ih h)

/-- Relation from actual read-selected, allocated, non-hole row data to finite levels.
A hole is never evidence for a genuine zero, although the upstream row decoder maps it to zero.
The premise must be enforced or proved for all reached IDs. -/
inductive ValidRep (s : Arena) : Nat → Level → Prop
  | zero : getRow s i = some row → row.kind = .zero → ValidRep s i .zero
  | succ : getRow s i = some row → row.kind = .succ →
      ValidRep s row.a.toNat l → ValidRep s i (.succ l)
  | max : getRow s i = some row → row.kind = .max →
      ValidRep s row.a.toNat x → ValidRep s row.b.toNat y → ValidRep s i (.max x y)
  | imax : getRow s i = some row → row.kind = .imax →
      ValidRep s row.a.toNat x → ValidRep s row.b.toNat y → ValidRep s i (.imax x y)
  | param : getRow s i = some row → row.kind = .param → ValidRep s i (.param row.a.toNat)
  | mvar : getRow s i = some row → row.kind = .mvar → ValidRep s i (.mvar row.a.toNat)

theorem validRep_refines (h : ValidRep s i l) : Represents (viewStore s) i l := by
  induction h with
  | zero h k => exact .zero (by simp [viewStore,getView,h,decodeRow,k])
  | succ h k _ ih => exact .succ (by simp [viewStore,getView,h,decodeRow,k]) ih
  | max h k _ _ ih1 ih2 => exact .max (by simp [viewStore,getView,h,decodeRow,k]) ih1 ih2
  | imax h k _ _ ih1 ih2 => exact .imax (by simp [viewStore,getView,h,decodeRow,k]) ih1 ih2
  | param h k => exact .param (by simp [viewStore,getView,h,decodeRow,k])
  | mvar h k => exact .mvar (by simp [viewStore,getView,h,decodeRow,k])

/-- Conditional refinement theorem for the mechanically extracted pinned Rust branch body. -/
theorem extracted_guard_sound (h : ValidRep s i l) (r : runZero fuel s i = some true) :
    ∀ ρ : Values, l.eval ρ = 0 :=
  source_guard_sound (validRep_refines h) (run_refines r)

/-- Fail-closed validation of concrete arena rows, rejecting every hole, invalid read
or cycle (as fuel exhaustion). This is an integration proposal, not upstream code. -/
def checkedLevel : Nat → Arena → Nat → Option Level
  | 0, _, _ => none
  | f+1, s, i => do
    let row ← getRow s i
    match row.kind with
    | .hole => none
    | .zero => some .zero
    | .succ => return .succ (← checkedLevel f s row.a.toNat)
    | .max => return .max (← checkedLevel f s row.a.toNat) (← checkedLevel f s row.b.toNat)
    | .imax => return .imax (← checkedLevel f s row.a.toNat) (← checkedLevel f s row.b.toNat)
    | .param => return .param row.a.toNat
    | .mvar => return .mvar row.a.toNat

theorem checkedLevel_valid (h : checkedLevel fuel s i = some l) : ValidRep s i l := by
  induction fuel generalizing i l with
  | zero => simp [checkedLevel] at h
  | succ f ih =>
    rw [checkedLevel] at h
    cases hr : getRow s i with
    | none => simp [hr] at h
    | some row =>
      simp only [hr] at h
      cases hk : row.kind with
      | hole => simp [hk] at h
      | zero => simp [hk] at h; subst l; exact .zero hr hk
      | param => simp [hk] at h; subst l; exact .param hr hk
      | mvar => simp [hk] at h; subst l; exact .mvar hr hk
      | succ =>
        cases ha : checkedLevel f s row.a.toNat with
        | none => simp [hk,ha] at h
        | some a => simp [hk,ha] at h; subst l; exact .succ hr hk (ih ha)
      | max =>
        cases ha : checkedLevel f s row.a.toNat with
        | none => simp [hk,ha] at h
        | some a =>
          cases hb : checkedLevel f s row.b.toNat with
          | none => simp [hk,ha,hb] at h
          | some b => simp [hk,ha,hb] at h; subst l; exact .max hr hk (ih ha) (ih hb)
      | imax =>
        cases ha : checkedLevel f s row.a.toNat with
        | none => simp [hk,ha] at h
        | some a =>
          cases hb : checkedLevel f s row.b.toNat with
          | none => simp [hk,ha,hb] at h
          | some b => simp [hk,ha,hb] at h; subst l; exact .imax hr hk (ih ha) (ih hb)

theorem checked_extracted_guard_sound (h : checkedLevel budget s i = some l)
    (r : runZero fuel s i = some true) : ∀ ρ : Values, l.eval ρ = 0 :=
  extracted_guard_sound (checkedLevel_valid h) r

-- Concrete regression: actual decoder treats a hole as zero, but validation rejects.
def holeDemo : Arena := ⟨#[], #[#[⟨.hole,0,0⟩]]⟩
example : runZero 1 holeDemo 0 = some true := by rfl
example : checkedLevel 1 holeDemo 0 = none := by rfl
-- Real local-bit dispatch to overlay, read slot zero, then iMax with its
-- right child pointing to base zero. Both branches are validated.
def routingDemo : Arena :=
  ⟨#[⟨.imax,1,0⟩], #[#[⟨.zero,0,0⟩,⟨.param,7,0⟩]]⟩
example : checkedLevel 2 routingDemo 2147483648 = some (.imax (.param 7) .zero) := by rfl
example : runZero 2 routingDemo 2147483648 = some true := by rfl
example : ∀ ρ : Values, (Level.imax (.param 7) .zero).eval ρ = 0 :=
  checked_extracted_guard_sound (s:=routingDemo) (i:=2147483648) (budget:=2) (fuel:=2) rfl rfl

#print axioms checkedLevel_valid
#print axioms checked_extracted_guard_sound
#print axioms run_refines
#print axioms validRep_refines
#print axioms extracted_guard_sound
end KernelLevels.SourceGuard.Extracted