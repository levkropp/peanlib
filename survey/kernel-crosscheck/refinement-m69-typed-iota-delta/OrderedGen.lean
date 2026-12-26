import RulePreserve
import Lean4Lean.Theory.Typing.Lemmas
namespace RustRec
open Lean4Lean RustApp RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def genSignatures (s : SimpleSig) : List (Name × VConstant) :=
  [(s.typeName,⟨0,(genInd s).cval.ty⟩)]++
  s.ctors.map (fun c=>(c.name,⟨0,ctorType s c⟩))++
  [(s.recName,⟨1,recType s⟩)]

/-- Independently validates each type against only preceding declarations
in source generation order. No arbitrary recursive signature environment. -/
def checkedAddConst (env : VEnv) (p : Name × VConstant) : Option VEnv := do
  let .sort _ ← infer env p.2.uvars [] p.2.type | none
  env.addConst p.1 p.2

theorem checked_add_const_ordered (env next : VEnv) (p : Name × VConstant)
    (ordered : env.Ordered) (h : checkedAddConst env p=some next) : next.Ordered := by
  unfold checkedAddConst at h
  cases hi : infer env p.2.uvars [] p.2.type with
  | none => simp [hi] at h
  | some ty =>
    cases ty <;> simp [hi] at h
    case sort u =>
      exact .const ordered ⟨u,infer_sound hi⟩ h

def checkedSignatures (env : VEnv) : List (Name × VConstant)→Option VEnv
  | []=>some env
  | p::ps=>do checkedSignatures (←checkedAddConst env p) ps

theorem checked_signatures_ordered (env next : VEnv) (ps : List (Name × VConstant))
    (ordered : env.Ordered) (h : checkedSignatures env ps=some next) : next.Ordered := by
  induction ps generalizing env with
  | nil => cases h;exact ordered
  | cons p ps ih =>
    change ((checkedAddConst env p).bind fun e=>checkedSignatures e ps)=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨mid,hm,hr⟩ := h
    exact ih _ (checked_add_const_ordered _ _ _ ordered hm) hr

/-- Closed equation schema generated from source ordinary rule LHS and
RHS with exact motive/minor/field binders. Checking the equation's type
only permits extension of the independent Ordered *typing* environment;
not yet semantic permission to add an arbitrary equality. -/
def ruleEq (s : SimpleSig) (j : Nat) (c : SimpleCtor) : VDefEq :=
  ⟨1,wrapLam (prefixTypes s++selfFields s c.arity) (lhsBody s c),
      ruleRhs s j c,ruleType s c⟩

def checkedRule (env : VEnv) (df : VDefEq) : Option VEnv :=
  if infer env df.uvars [] df.lhs=some df.type ∧ infer env df.uvars [] df.rhs=some df.type then
    some (env.addDefEq df)
  else none

theorem checked_rule_ordered (env next : VEnv) (df : VDefEq) (ordered : env.Ordered)
    (h : checkedRule env df=some next) :
    df.WF env ∧ next.Ordered := by
  unfold checkedRule at h
  split at h
  · rename_i he
    cases h
    have wf : df.WF env := ⟨infer_sound he.1,infer_sound he.2⟩
    exact ⟨wf,.defeq ordered wf⟩
  · cases h

def checkedRules (env : VEnv) : List VDefEq→Option VEnv
  | []=>some env
  | d::ds=>do checkedRules (←checkedRule env d) ds

theorem checked_rules_ordered (env next : VEnv) (ds : List VDefEq)
    (ordered : env.Ordered) (h : checkedRules env ds=some next) : next.Ordered := by
  induction ds generalizing env with
  | nil => cases h;exact ordered
  | cons d ds ih =>
    change ((checkedRule env d).bind fun e=>checkedRules e ds)=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨mid,hm,hr⟩ := h
    exact ih _ (checked_rule_ordered _ _ _ ordered hm).2 hr

def schemaEquations (s : SimpleSig) : List VDefEq :=
  s.ctors.zipIdx.map fun (c,j)=>ruleEq s j c

def checkedOrdinaryTyping (s : SimpleSig) : Option VEnv := do
  let e ← checkedSignatures VEnv.empty (genSignatures s)
  checkedRules e (schemaEquations s)

theorem checked_ordinary_typing_ordered (s : SimpleSig) (env : VEnv)
    (h : checkedOrdinaryTyping s=some env) : env.Ordered := by
  unfold checkedOrdinaryTyping at h
  change ((checkedSignatures VEnv.empty (genSignatures s)).bind fun mid=>checkedRules mid (schemaEquations s))=some env at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨mid,hm,hr⟩ := h
  exact checked_rules_ordered _ _ _ (checked_signatures_ordered _ _ _ .empty hm) hr

#print axioms checked_add_const_ordered
#print axioms checked_signatures_ordered
#print axioms checked_rule_ordered
#print axioms checked_rules_ordered
#print axioms checked_ordinary_typing_ordered
end RustRec
