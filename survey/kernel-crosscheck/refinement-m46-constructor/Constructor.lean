import Positivity
import KernelLevels.Right
namespace SleanInd
open KernelLevels
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Crossed constructor parameters/fields are native locals, not arbitrary
constant-bearing replacements. This exactly models the name-bearing effect of
instantiate_rev under binder depth d; free variables do not lift. -/
def instantiateLocals (crossed : List Nat) (d : Nat) : Term→Term
  | .bvar i =>
    if i<d then .bvar i
    else match crossed.reverse[i-d]? with
      | some x => .fvar x
      | none => .bvar (i-crossed.length)
  | .app a b => .app (instantiateLocals crossed d a) (instantiateLocals crossed d b)
  | .lam a b => .lam (instantiateLocals crossed d a) (instantiateLocals crossed (d+1) b)
  | .pi a b => .pi (instantiateLocals crossed d a) (instantiateLocals crossed (d+1) b)
  | .letE a b c => .letE (instantiateLocals crossed d a) (instantiateLocals crossed d b) (instantiateLocals crossed (d+1) c)
  | .mdata id a => .mdata id (instantiateLocals crossed d a)
  | .proj n i a => .proj n i (instantiateLocals crossed d a)
  | t => t

theorem instantiate_locals_names (crossed : List Nat) (d : Nat) (t : Term) :
    constNames (instantiateLocals crossed d t)=constNames t := by
  induction t generalizing d <;> simp [instantiateLocals,constNames, *]
  split
  · rfl
  · split <;> rfl

theorem instantiate_locals_occurrence (names crossed : List Nat) (d : Nat) (t : Term) :
    namesOneOf names (instantiateLocals crossed d t)=namesOneOf names t := by
  apply Bool.eq_iff_iff.mpr
  rw [name_occurs_exact,name_occurs_exact,instantiate_locals_names]

/-- Existing exact upstream model of universe checks, at the same pinned
implementation source. The resulting mathematical inequality is universal in
the universe assignment, not an assumed callback property. -/
def universeGuard (result field : Level) : Bool :=
  levelGeq result field || normalizesToZero result

def UniverseAdmissible (result field : Level) : Prop :=
  ∀ ρ : Values, field.eval ρ ≤ result.eval ρ ∨ result.eval ρ=0

theorem universe_guard_sound (result field : Level) (h : universeGuard result field=true) :
    UniverseAdmissible result field := by
  simp [universeGuard] at h
  intro ρ
  rcases h with h|h
  · exact Or.inl (levelGeq_right ρ h)
  · exact Or.inr (normalizesToZero_right ρ h)

/-- For all universe assignments, mutual result levels accepted by native
level_equiv have equal mathematical universes (upstream verified model). -/
theorem mutual_result_level_sound (a b : Level) (h : levelEquiv a b=true) :
    ∀ ρ : Values, a.eval ρ=b.eval ρ := by
  intro ρ
  exact levelEquiv_right ρ h

structure Parameter where
  localId : Nat
  type : Term

def paramTerms (params : List Parameter) : List Term :=
  params.map (fun p => .fvar p.localId)

structure ConstructorOracle where
  typeCheck : Term→Bool
  defeq : Nat→Term→Term→Bool
  ensureType : Nat→Term→Option Level
  freshLocal : Nat→Term→Option Nat
  positivity : PosOracle

/-- Separate semantic contracts for operations outside the local constructor
checker. Unlike the level guard, their actual implementation soundness is
not proved by this milestone. -/
structure ConstructorSem where
  TypeChecked : Term→Prop
  DefEq : Nat→Term→Term→Prop
  HasSort : Nat→Term→Level→Prop
  Fresh : Nat→Term→Nat→Prop
  Norm : Nat→Term→Term→Prop
  PosFresh : Nat→Term→Nat→Prop

def OracleCorrect (o : ConstructorOracle) (s : ConstructorSem) : Prop :=
  (∀ t, o.typeCheck t=true → s.TypeChecked t) ∧
  (∀ k a b, o.defeq k a b=true → s.DefEq k a b) ∧
  (∀ k a l, o.ensureType k a=some l → s.HasSort k a l) ∧
  (∀ k a x, o.freshLocal k a=some x → s.Fresh k a x) ∧
  (∀ k a b, o.positivity.whnf k a=some b → s.Norm k a b) ∧
  (∀ k a x, o.positivity.mkLocal k a=some x → s.PosFresh k a x)

/-- Source check_constructors, following the raw Pi telescope, instantiating
each domain using all crossed locals and opening each fresh field. Unsafe
blocks are not admitted in this restricted axiom-free model. -/
def walkConstructor (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (o : ConstructorOracle) (posFuel : Nat) :
    List Nat→Term→Bool
  | crossed,.pi d b =>
    let i := crossed.length
    let domain := instantiateLocals crossed 0 d
    match params[i]? with
    | some p =>
      if o.defeq i domain p.type then
        walkConstructor names params targets target result o posFuel (crossed++[p.localId]) b
      else false
    | none =>
      match o.ensureType i domain with
      | none => false
      | some field =>
        if universeGuard result field &&
            checkPos names (paramTerms params) targets o.positivity posFuel i domain then
          match o.freshLocal i domain with
          | none => false
          | some x => walkConstructor names params targets target result o posFuel (crossed++[x]) b
        else false
  | crossed,t =>
    sourceAppGuard names (paramTerms params) target (instantiateLocals crossed 0 t)

def checkConstructor (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (o : ConstructorOracle) (posFuel : Nat) (t : Term) : Bool :=
  o.typeCheck t && walkConstructor names params targets target result o posFuel [] t

inductive ConstructorFields (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (s : ConstructorSem) : List Nat→Term→Prop where
  | parameter {crossed d b p} :
      params[crossed.length]?=some p →
      s.DefEq crossed.length (instantiateLocals crossed 0 d) p.type →
      ConstructorFields names params targets target result s (crossed++[p.localId]) b →
      ConstructorFields names params targets target result s crossed (.pi d b)
  | field {crossed d b field x} :
      params[crossed.length]?=none →
      s.HasSort crossed.length (instantiateLocals crossed 0 d) field →
      UniverseAdmissible result field →
      Positive names (paramTerms params) targets s.Norm s.PosFresh crossed.length
        (instantiateLocals crossed 0 d) →
      s.Fresh crossed.length (instantiateLocals crossed 0 d) x →
      ConstructorFields names params targets target result s (crossed++[x]) b →
      ConstructorFields names params targets target result s crossed (.pi d b)
  | returnType {crossed t} :
      ValidIndApp names (paramTerms params) target (instantiateLocals crossed 0 t) →
      ConstructorFields names params targets target result s crossed t

theorem walk_constructor_sound (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (o : ConstructorOracle) (s : ConstructorSem)
    (oc : OracleCorrect o s) (posFuel : Nat) (t : Term) (crossed : List Nat)
    (h : walkConstructor names params targets target result o posFuel crossed t=true) :
    ConstructorFields names params targets target result s crossed t := by
  induction t generalizing crossed <;> simp only [walkConstructor] at h
  all_goals try exact .returnType ((source_app_guard_exact _ _ _ _).mp h)
  case pi d b ihd ihb =>
    cases hp : params[crossed.length]? with
    | some p =>
      by_cases he : o.defeq crossed.length (instantiateLocals crossed 0 d) p.type=true
      · simp [hp,he] at h
        exact .parameter hp (oc.2.1 _ _ _ he) (ihb _ h)
      · simp [hp,he] at h
    | none =>
      cases hl : o.ensureType crossed.length (instantiateLocals crossed 0 d) with
      | none => simp [hp,hl] at h
      | some l =>
        by_cases hg : universeGuard result l && checkPos names (paramTerms params) targets o.positivity posFuel crossed.length (instantiateLocals crossed 0 d)
        · cases hf : o.freshLocal crossed.length (instantiateLocals crossed 0 d) with
          | none => simp [hp,hl,hg,hf] at h
          | some x =>
            simp [hp,hl,hg,hf] at h
            have hc : universeGuard result l=true ∧ checkPos names (paramTerms params) targets o.positivity posFuel crossed.length (instantiateLocals crossed 0 d)=true := by simpa using hg
            have pos := check_positivity_sound names (paramTerms params) targets o.positivity s.Norm s.PosFresh
              oc.2.2.2.2.1 oc.2.2.2.2.2 posFuel crossed.length (instantiateLocals crossed 0 d) hc.2
            exact .field hp (oc.2.2.1 _ _ _ hl) (universe_guard_sound _ _ hc.1) pos (oc.2.2.2.1 _ _ _ hf) (ihb _ h)
        · simp [hp,hl,hg] at h

theorem constructor_sound (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (o : ConstructorOracle) (s : ConstructorSem)
    (oc : OracleCorrect o s) (posFuel : Nat) (t : Term)
    (h : checkConstructor names params targets target result o posFuel t=true) :
    s.TypeChecked t ∧ ConstructorFields names params targets target result s [] t := by
  simp [checkConstructor] at h
  exact ⟨oc.1 t h.1,walk_constructor_sound _ _ _ _ _ _ _ oc _ _ _ h.2⟩

#print axioms KernelLevels.levelGeq_right
#print axioms KernelLevels.normalizesToZero_right
#print axioms KernelLevels.levelEquiv_right
#print axioms instantiate_locals_occurrence
#print axioms universe_guard_sound
#print axioms mutual_result_level_sound
#print axioms walk_constructor_sound
#print axioms constructor_sound


/-- Independent free-variable occurrence specification. The native original
constructor has no FVars (M43/M44 metadata theorem once readback is linked). -/
def freeNames : Term→List Nat
  | .fvar x => [x]
  | .app a b | .lam a b | .pi a b => freeNames a ++ freeNames b
  | .letE a b c => freeNames a ++ freeNames b ++ freeNames c
  | .mdata _ a | .proj _ _ a => freeNames a
  | _ => []

theorem instantiate_locals_fvars (crossed : List Nat) (d : Nat) (t : Term) :
    ∀ x∈freeNames (instantiateLocals crossed d t), x∈freeNames t ∨ x∈crossed := by
  induction t generalizing d <;> simp [instantiateLocals,freeNames]
  case bvar i =>
    split
    · simp [freeNames]
    · split
      · rename_i v hv
        have hmem := List.mem_of_getElem? hv
        simp [freeNames] at *
        exact hmem
      · simp [freeNames]
  all_goals grind

theorem apps_fvars (head : Term) (args : List Term) :
    freeNames (mkApps head args)=freeNames head ++ args.flatMap freeNames := by
  induction args generalizing head with
  | nil => simp [mkApps]
  | cons a args ih =>
    change freeNames (mkApps (.app head a) args)=_
    rw [ih]
    simp [freeNames,List.append_assoc]

theorem param_occurs_in_result (names : List Nat) (params : List Parameter) (target : Target)
    (t : Term) (h : ValidIndApp names (paramTerms params) target t)
    (p : Parameter) (hp : p∈params) : p.localId∈freeNames t := by
  obtain ⟨indices,_,he,_⟩ := h
  rw [he,apps_fvars]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨.fvar p.localId,?_,by simp [freeNames]⟩
  apply List.mem_append_left
  exact List.mem_map_of_mem hp

/-- Every actual parameter local needed by the final app must have been crossed
from a closed/free-variable-free original raw return. Missing any parameter
cannot be hidden by matching a syntactically identical result constant. -/
theorem return_requires_all_params (names : List Nat) (params : List Parameter) (target : Target)
    (raw : Term) (crossed : List Nat) (hfree : freeNames raw=[])
    (accepted : sourceAppGuard names (paramTerms params) target (instantiateLocals crossed 0 raw)=true) :
    ∀ p∈params, p.localId∈crossed := by
  intro p hp
  have hvalid := (source_app_guard_exact _ _ _ _).mp accepted
  have hocc := param_occurs_in_result names params target _ hvalid p hp
  have h := instantiate_locals_fvars crossed 0 raw _ hocc
  simpa [hfree] using h

theorem missing_param_return_rejected (names : List Nat) (params : List Parameter) (target : Target)
    (raw : Term) (crossed : List Nat) (hfree : freeNames raw=[])
    (p : Parameter) (hp : p∈params) (hm : p.localId∉crossed) :
    sourceAppGuard names (paramTerms params) target (instantiateLocals crossed 0 raw)=false := by
  cases h : sourceAppGuard names (paramTerms params) target (instantiateLocals crossed 0 raw)
  · rfl
  · exact False.elim (hm (return_requires_all_params _ _ _ _ _ hfree h p hp))

#print axioms instantiate_locals_fvars
#print axioms return_requires_all_params
#print axioms missing_param_return_rejected


/-- Every accepted direct constructor derivation has some final telescope
return where all parameter locals were crossed. This is not assumed in the
source guard or in the field-check oracle. -/
theorem fields_have_complete_return (names : List Nat) (params : List Parameter)
    (targets : List Target) (target : Target) (result : Level) (s : ConstructorSem)
    (crossed : List Nat) (t : Term)
    (h : ConstructorFields names params targets target result s crossed t)
    (hfree : freeNames t=[]) :
    ∃ finished raw, (∀ p∈params,p.localId∈finished) ∧ freeNames raw=[] ∧
      ValidIndApp names (paramTerms params) target (instantiateLocals finished 0 raw) := by
  induction h with
  | parameter hp hdef hrest ih =>
    have hf := hfree
    simp [freeNames] at hf
    exact ih hf.2
  | field hp hs hu hpos hfresh hrest ih =>
    have hf := hfree
    simp [freeNames] at hf
    exact ih hf.2
  | returnType hvalid =>
    refine ⟨_,_,?_,hfree,hvalid⟩
    exact return_requires_all_params names params target _ _ hfree ((source_app_guard_exact _ _ _ _).mpr hvalid)

theorem accepted_constructor_complete_return (names : List Nat) (params : List Parameter) (targets : List Target)
    (target : Target) (result : Level) (o : ConstructorOracle) (s : ConstructorSem)
    (oc : OracleCorrect o s) (posFuel : Nat) (t : Term)
    (h : checkConstructor names params targets target result o posFuel t=true) (hfree : freeNames t=[]) :
    ∃ finished raw, (∀ p∈params,p.localId∈finished) ∧ freeNames raw=[] ∧
      ValidIndApp names (paramTerms params) target (instantiateLocals finished 0 raw) :=
  fields_have_complete_return names params targets target result s [] t (constructor_sound _ _ _ _ _ _ _ oc _ _ h).2 hfree

#print axioms fields_have_complete_return
#print axioms accepted_constructor_complete_return
end SleanInd
