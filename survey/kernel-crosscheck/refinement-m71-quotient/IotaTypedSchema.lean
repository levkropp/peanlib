import OrderedGen
import BetaFixture
namespace RustIota
open Lean4Lean RustRec RustCore RustApp RustEval RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem checked_rule_members (env next : VEnv) (d x : VDefEq)
    (h : checkedRule env d=some next) : next.defeqs x ↔ x=d ∨ env.defeqs x := by
  unfold checkedRule at h
  split at h
  · cases h
    rfl
  · cases h

theorem checked_rules_members (env next : VEnv) (ds : List VDefEq) (x : VDefEq)
    (h : checkedRules env ds=some next) : next.defeqs x ↔ x∈ds ∨ env.defeqs x := by
  induction ds generalizing env with
  | nil => cases h; simp
  | cons d ds ih =>
    change ((checkedRule env d).bind fun mid=>checkedRules mid ds)=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨mid,hm,hr⟩ := h
    rw [ih _ hr,checked_rule_members _ _ _ _ hm]
    simp [or_assoc,or_left_comm]

theorem ordered_iota_schema (s : SimpleSig) (env : VEnv) (c : SimpleCtor) (j : Nat)
    (h : checkedOrdinaryTyping s=some env) (hc : (c,j)∈s.ctors.zipIdx) :
    env.defeqs (ruleEq s j c) := by
  change ((checkedSignatures VEnv.empty (genSignatures s)).bind fun mid=>checkedRules mid (schemaEquations s))=some env at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨mid,hm,hr⟩ := h
  rw [checked_rules_members _ _ _ _ hr]
  exact Or.inl (List.mem_map.mpr ⟨(c,j),hc,rfl⟩)

/-- The closed accepted rule schema can be instantiated at the exact universe
list and lifted to any independently typed dependent argument spine. The
conclusion is in the independently generated typed-rule environment. -/
theorem ordered_iota_apply (s : SimpleSig) (env : VEnv) (c : SimpleCtor) (j : Nat)
    (h : checkedOrdinaryTyping s=some env) (hc : (c,j)∈s.ctors.zipIdx)
    (U : Nat) (Γ : List VExpr) (ls : List VLevel) (as : List VExpr) (A : VExpr)
    (hls : ∀ l∈ls,l.WF U) (hlen : ls.length=1)
    (hwalk : structuralWalk env U Γ ((ruleType s c).instL ls) as=some A) :
    env.IsDefEq U Γ
      (apps ((wrapLam (prefixTypes s++selfFields s c.arity) (lhsBody s c)).instL ls) as)
      (apps ((ruleRhs s j c).instL ls) as) A := by
  have eq : env.IsDefEq U Γ
      ((wrapLam (prefixTypes s++selfFields s c.arity) (lhsBody s c)).instL ls)
      ((ruleRhs s j c).instL ls) ((ruleType s c).instL ls) :=
    .extra (ordered_iota_schema _ _ _ _ h hc) hls hlen
  exact eq_app_walk_sound _ _ _ _ _ _ _ _ _ eq (same_args_eq_walk _ _ _ _ _ _ _ _ hwalk)

/-- Independently checked β traces on both schema endpoints produce the open
ordinary iota equality, including dependent output type. No assumed semantic
equations beyond membership in the checked generated typed-rule environment. -/
theorem ordered_iota_open (s : SimpleSig) (env : VEnv) (c : SimpleCtor) (j : Nat)
    (h : checkedOrdinaryTyping s=some env) (hc : (c,j)∈s.ctors.zipIdx)
    (U : Nat) (Γ : List VExpr) (ls : List VLevel) (as : List VExpr) (A pre post : VExpr)
    (hls : ∀ l∈ls,l.WF U) (hlen : ls.length=1)
    (hwalk : structuralWalk env U Γ ((ruleType s c).instL ls) as=some A)
    (leftSteps rightSteps : Nat)
    (hl : betaMany env U Γ A leftSteps (apps ((wrapLam (prefixTypes s++selfFields s c.arity) (lhsBody s c)).instL ls) as)=some pre)
    (hr : betaMany env U Γ A rightSteps (apps ((ruleRhs s j c).instL ls) as)=some post) :
    env.IsDefEq U Γ pre post A := by
  exact .trans (.symm (beta_many_sound _ _ _ _ _ _ _ hl))
    (.trans (ordered_iota_apply _ _ _ _ h hc _ _ _ _ _ hls hlen hwalk)
      (beta_many_sound _ _ _ _ _ _ _ hr))

#print axioms checked_rule_members
#print axioms checked_rules_members
#print axioms ordered_iota_schema
#print axioms ordered_iota_apply
#print axioms ordered_iota_open
end RustIota
