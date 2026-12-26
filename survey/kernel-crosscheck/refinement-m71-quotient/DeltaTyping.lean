import IotaTypedSchema
namespace RustDelta
open Lean4Lean RustRec RustApp RustCore RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Ordinary safe nonrecursive definition schema, with the original declared
universe arity and exact raw value. No theorem or opaque value is admitted. -/
def definitionEq (n : Name) (ci : VConstant) (value : VExpr) : VDefEq :=
  ⟨ci.uvars,.const n (VLevel.params ci.uvars),value,ci.type⟩

/-- Validate header and the value against preceding signatures before adding
the definition. The model is stricter than native conversion: exact
structural type inference, no conversion at declaration check. -/
def checkedDefinition (env : VEnv) (n : Name) (ci : VConstant) (value : VExpr) : Option VEnv := do
  let .sort _ ← infer env ci.uvars [] ci.type | none
  if infer env ci.uvars [] value ≠ some ci.type then none else
  let mid ← env.addConst n ci
  some (mid.addDefEq (definitionEq n ci value))

theorem checked_definition_sound (env next : VEnv) (n : Name) (ci : VConstant) (value : VExpr)
    (ordered : env.Ordered) (h : checkedDefinition env n ci value=some next) :
    next.Ordered ∧ next.defeqs (definitionEq n ci value) ∧ env≤next := by
  unfold checkedDefinition at h
  cases ht : infer env ci.uvars [] ci.type with
  | none => simp [ht] at h
  | some t =>
    cases t <;> simp [ht,Option.bind_eq_some_iff] at h
    case sort u =>
      obtain ⟨hv,mid,hm,he⟩ := h
      subst next
      have hmono := VEnv.addConst_le hm
      have hwf : ci.WF env := ⟨u,infer_sound ht⟩
      have hco : mid.constants n=some ci := by
        unfold VEnv.addConst at hm
        split at hm
        · cases hm
        · cases hm; simp
      have htyped := (infer_sound hv).mono hmono
      have heq : (definitionEq n ci value).WF mid :=
        ⟨VEnv.HasType.const0 hco (hwf.mono hmono),htyped⟩
      exact ⟨.defeq (.const ordered hwf hm) heq,Or.inl rfl,hmono.trans VEnv.addDefEq_le⟩

theorem checked_delta_apply (env next : VEnv) (n : Name) (ci : VConstant) (value : VExpr)
    (ordered : env.Ordered) (h : checkedDefinition env n ci value=some next)
    (U : Nat) (Γ : List VExpr) (ls : List VLevel) (as : List VExpr) (A : VExpr)
    (hls : ∀ l∈ls,l.WF U) (hlen : ls.length=ci.uvars)
    (hw : structuralWalk next U Γ (ci.type.instL ls) as=some A) :
    next.IsDefEq U Γ (apps (.const n ls) as) (apps (value.instL ls) as) A := by
  have mem := (checked_definition_sound _ _ _ _ _ ordered h).2.1
  have eq := VEnv.IsDefEq.extra (env:=next) (Γ:=Γ) mem hls hlen
  change next.IsDefEq U Γ
      ((VExpr.const n (VLevel.params ci.uvars)).instL ls)
      (value.instL ls) (ci.type.instL ls) at eq
  rw [VExpr.instL,VLevel.inst_map_id hlen] at eq
  exact eq_app_walk_sound _ _ _ _ _ _ _ _ _ eq (same_args_eq_walk _ _ _ _ _ _ _ _ hw)

#print axioms checked_definition_sound
#print axioms checked_delta_apply
end RustDelta
