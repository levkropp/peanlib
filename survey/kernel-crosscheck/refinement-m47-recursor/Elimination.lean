import Constructor
namespace SleanInd
open KernelLevels
set_option maxHeartbeats 8000000

structure FieldInfo where
  localId : Nat
  sort : Level

structure CtorInfo where
  fields : List FieldInfo
  resultArgs : List Term
  type : Term

/-- Exact native decision: non-proof field whose local is not among the
constructor result arguments forces elimination only into universe zero. -/
def dataFieldMissing (c : CtorInfo) : Bool :=
  c.fields.any (fun f => !normalizesToZero f.sort && !(c.resultArgs.contains (.fvar f.localId)))

/-- Native elim_only_at_universe_zero's direct block cardinality and singleton
constructor field check, after the raw telescope has been opened. -/
def elimOnlyZero (result : Level) (blocks : List (List CtorInfo)) : Bool :=
  if isNotZero result then false
  else match blocks with
    | [] => false
    | [ctors] => match ctors with
      | [] => false
      | [c] => dataFieldMissing c
      | _ => true
    | _ => true

theorem singleton_field_recovery (c : CtorInfo) (h : dataFieldMissing c=false)
    (f : FieldInfo) (hf : f∈c.fields) (ρ : Values) (hn : 0<f.sort.eval ρ) :
    Term.fvar f.localId∈c.resultArgs := by
  have hzero : normalizesToZero f.sort=false := by
    cases hz : normalizesToZero f.sort
    · rfl
    · have := normalizesToZero_right ρ hz; omega
  unfold dataFieldMissing at h
  simp at h
  have hfield := h f hf
  simpa [hzero] using hfield

/-- At any universe assignment where the datatype is Prop, permission for
large elimination entails precisely the native empty/singleton structural
condition. All computational singleton fields must appear as result locals. -/
theorem unrestricted_elimination_shape (result : Level) (blocks : List (List CtorInfo))
    (h : elimOnlyZero result blocks=false) (ρ : Values) (hprop : result.eval ρ=0)
    (nonempty : blocks≠[]) :
    ∃ ctors, blocks=[ctors] ∧ ctors.length≤1 ∧
      ∀ c∈ctors, ∀ f∈c.fields, 0<f.sort.eval ρ → Term.fvar f.localId∈c.resultArgs := by
  have hn : isNotZero result=false := by
    cases hz : isNotZero result
    · rfl
    · have := isNotZero_right ρ hz;omega
  rcases blocks with _|⟨ctors,rest⟩
  · exact False.elim (nonempty rfl)
  rcases rest with _|⟨b,rest⟩
  · rcases ctors with _|⟨c,ctors⟩
    · refine ⟨[],rfl,by decide,?_⟩
      simp
    · cases ctors
      · have hd : dataFieldMissing c=false := by simpa [elimOnlyZero,hn] using h
        refine ⟨[c],rfl,by simp,?_⟩
        intro c' hc f hf hpos
        simp at hc
        subst c'
        exact singleton_field_recovery c hd f hf ρ hpos
      · simp [elimOnlyZero,hn] at h
  · simp [elimOnlyZero,hn] at h

/-- More than one constructor or mutual datatype never permits large
elimination at an actual Prop assignment. -/
theorem multiple_ctors_prop_reject (result : Level) (a b : CtorInfo) (rest : List CtorInfo)
    (ρ : Values) (hprop : result.eval ρ=0) :
    elimOnlyZero result [a::b::rest]=true := by
  have hn : isNotZero result=false := by
    cases hz : isNotZero result
    · rfl
    · have := isNotZero_right ρ hz;omega
  simp [elimOnlyZero,hn]

def piDepth : Term→Nat
  | .pi _ b => 1+piDepth b
  | _ => 0

/-- Exact loop of init_k_target: after shape and level checks, it permits only
constructor Pi binders among the parameters. -/
def kFieldsOK (nparams : Nat) : Term→Bool
  | .pi _ b => if nparams=0 then false else kFieldsOK (nparams-1) b
  | _ => true

theorem k_fields_exact (nparams : Nat) (t : Term) : kFieldsOK nparams t=true ↔ piDepth t≤nparams := by
  induction t generalizing nparams <;> simp [kFieldsOK,piDepth, *]
  case pi d b ihd ihb =>
    by_cases h : nparams=0
    · simp [h]
    · 
      omega

def kTarget (result : Level) (nparams : Nat) (blocks : List (List CtorInfo)) : Bool :=
  match blocks with
  | [[c]] => normalizesToZero result && kFieldsOK nparams c.type
  | _ => false

theorem k_target_sound (result : Level) (nparams : Nat) (blocks : List (List CtorInfo))
    (h : kTarget result nparams blocks=true) :
    ∃ c, blocks=[[c]] ∧ (∀ ρ : Values,result.eval ρ=0) ∧ piDepth c.type≤nparams := by
  rcases blocks with _|⟨ctors,rest⟩
  · simp [kTarget] at h
  rcases rest with _|⟨a,b⟩
  · rcases ctors with _|⟨c,ctors⟩
    · simp [kTarget] at h
    · rcases ctors with _|⟨c',cs⟩
      · simp [kTarget] at h
        exact ⟨c,rfl,fun ρ => normalizesToZero_right ρ h.1,(k_fields_exact _ _).mp h.2⟩
      · simp [kTarget] at h
  · simp [kTarget] at h

/-- rec_lparams inserts the fresh elim-level parameter at the front only. -/
def recLParams (original : List Nat) (fresh : Option Nat) : List Nat :=
  match fresh with
  | none => original
  | some n => n::original

theorem rec_level_nodup (original : List Nat) (fresh : Option Nat) (h : original.Nodup)
    (hf : ∀ n, fresh=some n → n∉original) : (recLParams original fresh).Nodup := by
  cases fresh with
  | none => exact h
  | some n => simp [recLParams,h,hf n rfl]

#print axioms singleton_field_recovery
#print axioms unrestricted_elimination_shape
#print axioms multiple_ctors_prop_reject
#print axioms k_fields_exact
#print axioms k_target_sound
#print axioms rec_level_nodup
end SleanInd
