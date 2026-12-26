import Abstraction
namespace SleanInd
set_option maxHeartbeats 8000000

def termsOf (ls : List Local) : List Term := ls.map (fun l => .fvar l.localId)

structure RecursiveField where
  recName : Nat
  recLevels : List Nat
  localId : Nat
  inner : List Local
  indices : List Term

def headRecursiveApp (params motives minors : List Local) (r : RecursiveField) : Term :=
  mkApps (.const r.recName r.recLevels)
    (termsOf params ++ termsOf motives ++ termsOf minors ++ r.indices ++
      [mkApps (.fvar r.localId) (termsOf r.inner)])

def localIH (params motives minors : List Local) (r : RecursiveField) : Term :=
  mkBinding true r.inner (headRecursiveApp params motives minors r)

theorem recursive_app_spine (params motives minors : List Local) (r : RecursiveField) :
    sourceSpine (headRecursiveApp params motives minors r)=
      (.const r.recName r.recLevels,termsOf params ++ termsOf motives ++ termsOf minors ++
       r.indices ++ [mkApps (.fvar r.localId) (termsOf r.inner)]) := by
  rw [source_spine_exact]
  exact spine_const_app _ _ _

theorem recursive_app_arity (params motives minors : List Local) (r : RecursiveField) :
    (sourceSpine (headRecursiveApp params motives minors r)).2.length =
      params.length+motives.length+minors.length+r.indices.length+1 := by
  rw [recursive_app_spine]
  simp [termsOf,Nat.add_assoc]

structure RuleInputs where
  ctorName : Nat
  params : List Local
  motives : List Local
  minors : List Local
  fields : List Local
  minor : Nat
  recursiveFields : List RecursiveField

def ruleBody (r : RuleInputs) : Term :=
  mkApps (.fvar r.minor) (termsOf r.fields ++ r.recursiveFields.map (localIH r.params r.motives r.minors))

def ruleBinders (r : RuleInputs) : List Local := r.params++r.motives++r.minors++r.fields

structure GeneratedRule where
  ctorName : Nat
  nfields : Nat
  rhs : Term

def mkRecRule (r : RuleInputs) : GeneratedRule :=
  ⟨r.ctorName,r.fields.length,mkBinding true (ruleBinders r) (ruleBody r)⟩

theorem spine_fvar_app (x : Nat) (args : List Term) :
    spine (mkApps (.fvar x) args)=(.fvar x,args) := by
  unfold spine
  rw [spineAux_mkApps]
  simp [spineAux]

theorem rule_body_spine (r : RuleInputs) :
    sourceSpine (ruleBody r)=(.fvar r.minor,termsOf r.fields ++ r.recursiveFields.map (localIH r.params r.motives r.minors)) := by
  rw [source_spine_exact]
  exact spine_fvar_app _ _

theorem rule_body_arity (r : RuleInputs) :
    (sourceSpine (ruleBody r)).2.length = r.fields.length+r.recursiveFields.length := by
  rw [rule_body_spine]
  simp [termsOf]

def lamDepth : Term→Nat
  | .lam _ b => 1+lamDepth b
  | _ => 0

theorem binding_lam_depth (prior : List Nat) (ls : List Local) (body : Term) :
    lamDepth (bindAbstracted true prior ls body)=ls.length+lamDepth body := by
  induction ls generalizing prior <;> simp [bindAbstracted,lamDepth, *]
  omega

theorem abstract_fvar_app_no_lambda (ids : List Nat) (x : Nat) (args : List Term) :
    lamDepth (abstractLocals ids 0 (mkApps (.fvar x) args))=0 := by
  -- A foldl over a non-lambda head either stays the (abstracted) variable
  -- or produces an application at the outermost root.
  have h : ∀ (xs : List Term) (t : Term), (lamDepth (abstractLocals ids 0 t)=0) →
      lamDepth (abstractLocals ids 0 (mkApps t xs))=0 := by
    intro xs
    induction xs with
    | nil => intro t ht; exact ht
    | cons a xs ih =>
      intro t ht
      change lamDepth (abstractLocals ids 0 (mkApps (.app t a) xs))=0
      exact ih _ rfl
  apply h
  unfold abstractLocals
  split <;> rfl

/-- Exact generated-rule binder count matches ordinary native iota's
params/motives/minors prefix followed by precisely nfields. -/
theorem generated_rule_lambda_count (r : RuleInputs) :
    lamDepth (mkRecRule r).rhs =
      r.params.length+r.motives.length+r.minors.length+(mkRecRule r).nfields := by
  unfold mkRecRule mkBinding
  rw [binding_lam_depth]
  change (ruleBinders r).length+lamDepth (abstractLocals (localIds (ruleBinders r)) 0 (ruleBody r)) = _
  unfold ruleBody
  rw [abstract_fvar_app_no_lambda]
  simp [ruleBinders,Nat.add_assoc]

theorem generated_rule_closed (r : RuleInputs)
    (domains : DomainsScoped [] (ruleBinders r)) (scope : ScopedAt (ruleBody r) 0)
    (free : ∀ x∈freeNames (ruleBody r),x∈localIds (ruleBinders r)) :
    ScopedAt (mkRecRule r).rhs 0 ∧ freeNames (mkRecRule r).rhs=[] :=
  mk_binding_closed true _ _ domains scope free

/-- Actual BlockTc.rule_preserves_type's evaluation, expected type, WHNF
reduct, actual type, identity fast path or native conversion. Semantic validity
of the evaluator and conversion is an explicit independent obligation. -/
structure ReductionOracle (V T : Type) where
  eval : Term→Option V
  typeOf : V→Option T
  whnf : V→Option V
  deq : T→T→Bool

def rulePreservesType {V T : Type} [DecidableEq T] (o : ReductionOracle V T) (lhs : Term) : Option Bool := do
  let v ← o.eval lhs
  let expected ← o.typeOf v
  let reduct ← o.whnf v
  let actual ← o.typeOf reduct
  pure (if actual=expected then true else o.deq actual expected)

structure ReductionSem (V T : Type) where
  Denotes : Term→V→Prop
  HasType : V→T→Prop
  SameValue : V→V→Prop
  TypeEq : T→T→Prop

def ReductionCorrect {V T : Type} (o : ReductionOracle V T) (s : ReductionSem V T) : Prop :=
  (∀ e v, o.eval e=some v → s.Denotes e v) ∧
  (∀ v t, o.typeOf v=some t → s.HasType v t) ∧
  (∀ v r, o.whnf v=some r → s.SameValue v r) ∧
  (∀ a b, o.deq a b=true → s.TypeEq a b) ∧
  (∀ t, s.TypeEq t t)

theorem rule_check_type_preservation {V T : Type} [DecidableEq T]
    (o : ReductionOracle V T) (s : ReductionSem V T) (oc : ReductionCorrect o s) (lhs : Term)
    (h : rulePreservesType o lhs=some true) :
    ∃ v reduct expected actual, s.Denotes lhs v ∧ s.HasType v expected ∧ s.SameValue v reduct ∧
      s.HasType reduct actual ∧ s.TypeEq actual expected := by
  unfold rulePreservesType at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨v,hv,expected,he,reduct,hr,actual,ha,hd⟩ := h
  refine ⟨v,reduct,expected,actual,oc.1 _ _ hv,oc.2.1 _ _ he,oc.2.2.1 _ _ hr,oc.2.1 _ _ ha,?_⟩
  by_cases hh : actual=expected
  · subst actual; exact oc.2.2.2.2 expected
  · simp [hh] at hd; exact oc.2.2.2.1 _ _ hd

#print axioms recursive_app_spine
#print axioms recursive_app_arity
#print axioms rule_body_spine
#print axioms rule_body_arity
#print axioms generated_rule_lambda_count
#print axioms generated_rule_closed
#print axioms rule_check_type_preservation
end SleanInd
