import ClosureSupport
import SourceProjection
namespace SleanProj
open Lean4Lean SleanIota

structure CtorMeta where
  induct : Nat
  params : Nat
  fields : Nat

/-- Exact source eval.rs proj_field guard, applied to actual constructor
head metadata and ordered readback args. Source doesn't independently check
saturation here; valid typing provides exact ctor args. -/
def projField (s i k : Nat) (ctor : CtorMeta) (args : List α) : Option α :=
  if ProjectionExtract.fieldGuard (ctor.induct == s) ctor.params i k then args[ProjectionExtract.fieldIndex ctor.params i]? else none

theorem projField_exact (s i : Nat) (c : CtorMeta) (params fields : List α)
    (hs : c.induct = s) (hp : params.length = c.params)
    (hi : i < fields.length) :
    projField s i (params++fields).length c (params++fields) = fields[i]? := by
  have hlt : c.params+i < (params++fields).length := by simp [List.length_append,hp]; omega
  simp [projField,ProjectionExtract.fieldGuard,ProjectionExtract.fieldIndex,hs,← hp,List.getElem?_append_right]

theorem wrong_structure (s i k : Nat) (c : CtorMeta) (args : List α)
    (h : c.induct ≠ s) : projField s i k c args = none := by simp [projField,ProjectionExtract.fieldGuard,ProjectionExtract.fieldIndex,h]

theorem out_of_range (s i : Nat) (c : CtorMeta) (params fields : List α)
    (hp : params.length = c.params) (hi : fields.length ≤ i) :
    projField s i (params++fields).length c (params++fields) = none := by
  have hh : ¬ c.params+i < (params++fields).length := by simp [List.length_append,hp]; omega
  simp only [List.length_append] at hh
  simp [projField,ProjectionExtract.fieldGuard,ProjectionExtract.fieldIndex,hh]

/-- Source uses unread placeholder for a prior field exactly when its body
doesn't read the binder. Changing that placeholder cannot change result. -/
theorem inst_unused (b x y : VExpr) (h : ¬ Reads b 0) :
    b.inst x = b.inst y := by
  rw [VExpr.inst_eq,VExpr.inst_eq]
  apply subst_reads_agree
  intro i hi
  cases i with
  | zero => exact False.elim (h hi)
  | succ j => rfl

/-- Ordered dependent telescope consumption, prior projections not their
potential reducts. The source whnf/inst contracts are separate premises. -/
def consume : VExpr → List VExpr → Option VExpr
  | t,[] => some t
  | .forallE _ b,p::ps => consume (b.inst p) ps
  | _,_ => none

/-- Actual proj_type loop's use-arg branch: previous written projection if
used, placeholder otherwise; uses is trusted only with explicit read-set
proof. No approximation of dependent field types. -/
def consumeSource (uses : VExpr → Bool) (unread : VExpr) :
    VExpr → List VExpr → Option VExpr
  | t,[] => some t
  | .forallE _ b,p::ps =>
    consumeSource uses unread (b.inst (if uses b then p else unread)) ps
  | _,_ => none

theorem consumeSource_exact (uses : VExpr → Bool) (unread : VExpr)
    (sound : ∀ b, uses b = false → ¬ Reads b 0)
    (t : VExpr) (ps : List VExpr) :
    consumeSource uses unread t ps = consume t ps := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    cases t with
    | forallE A b =>
      cases h : uses b
      · simp only [consumeSource,consume,h,Bool.false_eq_true,if_false]
        rw [inst_unused b unread p (sound b h)]
        exact ih (b.inst p)
      · simp [consumeSource,consume,h,ih]
    | _ => rfl

def fieldType (t : VExpr) (params priorProj : List VExpr) : Option VExpr := do
  let afterParams ← consume t params
  let residual ← consume afterParams priorProj
  let .forallE dom _ := residual | none
  return dom

def sourceFieldType (uses : VExpr→Bool) (unread : VExpr) (t : VExpr)
    (params priorProj : List VExpr) : Option VExpr := do
  let afterParams ← consume t params
  let residual ← consumeSource uses unread afterParams priorProj
  let .forallE dom _ := residual | none
  return dom

theorem sourceFieldType_exact (uses : VExpr → Bool) (unread : VExpr)
    (sound : ∀ b, uses b = false → ¬ Reads b 0)
    (t : VExpr) (params priorProj : List VExpr) :
    sourceFieldType uses unread t params priorProj = fieldType t params priorProj := by
  simp [sourceFieldType,fieldType,consumeSource_exact uses unread sound]

#print axioms projField_exact
#print axioms wrong_structure
#print axioms out_of_range
#print axioms inst_unused
#print axioms consumeSource_exact
#print axioms sourceFieldType_exact
/-- Exact additional Prop guard in source. If a skipped binder is unread,
its field type needn't be a proposition because no projection of it is built. -/
def consumeGuarded (uses isProp : VExpr → Bool) (isPropType : Bool) (unread : VExpr) :
    VExpr → List VExpr → Option VExpr
  | t,[] => some t
  | .forallE dom b,p::ps =>
    if uses b then
      if isPropType && !isProp dom then none
      else consumeGuarded uses isProp isPropType unread (b.inst p) ps
    else consumeGuarded uses isProp isPropType unread (b.inst unread) ps
  | _,_ => none

theorem guarded_success (uses isProp : VExpr → Bool) (isPropType : Bool) (unread : VExpr)
    (sound : ∀ b, uses b = false → ¬ Reads b 0) (t : VExpr) (ps : List VExpr) (result : VExpr)
    (h : consumeGuarded uses isProp isPropType unread t ps = some result) :
    consume t ps = some result := by
  induction ps generalizing t with
  | nil => exact h
  | cons p ps ih =>
    cases t with
    | forallE dom b =>
      cases hu : uses b
      · simp only [consumeGuarded, hu, Bool.false_eq_true, if_false] at h
        rw [inst_unused b unread p (sound b hu)] at h
        exact ih (b.inst p) h
      · simp only [consumeGuarded, hu, if_true] at h
        split at h
        · contradiction
        · exact ih (b.inst p) h
    | _ => simp [consumeGuarded] at h

def guardedFieldType (uses isProp : VExpr → Bool) (isPropType : Bool)
    (unread t : VExpr) (params priorProj : List VExpr) : Option VExpr := do
  let afterParams ← consume t params
  let residual ← consumeGuarded uses isProp isPropType unread afterParams priorProj
  let .forallE dom _ := residual | none
  if isPropType && !isProp dom then none else some dom

theorem guardedField_success (uses isProp : VExpr → Bool) (isPropType : Bool)
    (unread t : VExpr) (params priorProj : List VExpr) (result : VExpr)
    (sound : ∀ b, uses b = false → ¬ Reads b 0)
    (h : guardedFieldType uses isProp isPropType unread t params priorProj = some result) :
    fieldType t params priorProj = some result := by
  unfold guardedFieldType at h
  cases hp : consume t params with
  | none => simp [hp] at h
  | some a =>
    cases hr : consumeGuarded uses isProp isPropType unread a priorProj with
    | none => simp [hp,hr] at h
    | some r =>
      have hh := guarded_success uses isProp isPropType unread sound a priorProj r hr
      cases r <;> simp [hp,hr] at h
      case forallE dom b =>
        unfold fieldType
        simp [hp,hh]
        exact h.2

#print axioms guarded_success
#print axioms guardedField_success
/-- On a 64-bit host the Rust usize casts and addition cannot overflow for
the two u32 inputs (the actual source guards and indexing use usize). -/
theorem index_fits_64 (params i : Nat) (hp : params < 2^32) (hi : i < 2^32) :
    ProjectionExtract.fieldIndex params i < 2^64 := by
  unfold ProjectionExtract.fieldIndex
  omega

theorem saturated_type_guard (same : Bool) (ctors args params indices : Nat)
    (h : ProjectionExtract.inductGuard same ctors args params indices = true) :
    same = true ∧ ctors = 1 ∧ args = params+indices := by
  simpa [ProjectionExtract.inductGuard, Bool.and_eq_true, and_assoc] using h

theorem prior_guard_exact (uses prop fieldProp : Bool) :
    ProjectionExtract.priorGuard uses prop fieldProp = true ↔
      (uses = true → prop = true → fieldProp = true) := by
  cases uses <;> cases prop <;> cases fieldProp <;> decide

theorem final_guard_exact (prop fieldProp : Bool) :
    ProjectionExtract.finalGuard prop fieldProp = true ↔
      (prop = true → fieldProp = true) := by
  cases prop <;> cases fieldProp <;> decide

#print axioms index_fits_64
#print axioms saturated_type_guard
#print axioms prior_guard_exact
#print axioms final_guard_exact
end SleanProj