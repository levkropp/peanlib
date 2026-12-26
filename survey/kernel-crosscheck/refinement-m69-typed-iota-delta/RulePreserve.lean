import SimpleGen
import TypedCongruence
namespace RustRec
open Lean4Lean RustApp RustInd RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def ruleCtx (s : SimpleSig) (c : SimpleCtor) : List VExpr :=
  extendCtx [] (prefixTypes s++selfFields s c.arity)
def lhsBody (s : SimpleSig) (c : SimpleCtor) : VExpr :=
  recResult s c.arity (mkCtorApp c 0)
def expectedType (s : SimpleSig) (c : SimpleCtor) : VExpr :=
  .app (.bvar (s.ctors.length+c.arity)) (mkCtorApp c 0)

/-- Explicit exact signature environment for checking generated types/rules,
with no additional defeq facts. This relative typing model does NOT imply
full inductive consistency or a verified native declaration extension. -/
def generatedEnv (s : SimpleSig) : VEnv :=
  ⟨fun n=>
    if n=s.typeName then some ⟨0,(genInd s).cval.ty⟩
    else if n=s.recName then some ⟨1,(genRec s).cval.ty⟩
    else (s.ctors.find? (fun c=>c.name==n)).map fun c=>⟨0,ctorType s c⟩,fun _=>False⟩

/-- Source rule_preserves_type compares independently inferred LHS and
reduct types, here exact structural common type. Source WHNF/reduct
correspondence is separate: supplied reduct must be the actual rule body. -/
def sourceRulePreserves (s : SimpleSig) (j : Nat) (c : SimpleCtor) : Bool :=
  if parseApp ExactRec.checkRust RecGrammar.checkRust &&
    parseApp ExactRec.preserveRust RecGrammar.preserveRust then
    match infer (generatedEnv s) 1 (ruleCtx s c) (lhsBody s c),
          infer (generatedEnv s) 1 (ruleCtx s c) (ruleBody s j c) with
    | some a,some b=>decide (a=expectedType s c ∧ b=expectedType s c)
    | _,_=>false
  else false

theorem source_rule_preserves_sound (s : SimpleSig) (j : Nat) (c : SimpleCtor)
    (h : sourceRulePreserves s j c=true) :
    (generatedEnv s).HasType 1 (ruleCtx s c) (lhsBody s c) (expectedType s c) ∧
    (generatedEnv s).HasType 1 (ruleCtx s c) (ruleBody s j c) (expectedType s c) := by
  simp only [sourceRulePreserves,source_check,source_preserve,Bool.and_self,↓reduceIte] at h
  split at h
  · rename_i a b ha hb
    have he : a=expectedType s c ∧ b=expectedType s c := of_decide_eq_true h
    exact ⟨he.1 ▸ infer_sound ha,he.2 ▸ infer_sound hb⟩
  · cases h

def sourceAllPreserve (s : SimpleSig) : Bool :=
  s.ctors.zipIdx.all fun (c,j)=>sourceRulePreserves s j c

theorem source_all_preserves_sound (s : SimpleSig) (c : SimpleCtor) (j : Nat)
    (h : sourceAllPreserve s=true) (hc : (c,j)∈s.ctors.zipIdx) :
    (generatedEnv s).HasType 1 (ruleCtx s c) (lhsBody s c) (expectedType s c) ∧
    (generatedEnv s).HasType 1 (ruleCtx s c) (ruleBody s j c) (expectedType s c) :=
  source_rule_preserves_sound _ _ _ ((List.all_eq_true.mp h) _ hc)

def allNames (s : SimpleSig) : List Name := s.typeName::s.recName::s.ctors.map SimpleCtor.name
def sourceCheckedSimple (s : SimpleSig) : Option IndBlock :=
  if (allNames s).Nodup && sourceAllPreserve s then sourceSimpleGen s else none

theorem source_checked_shape (s : SimpleSig) (b : IndBlock)
    (h : sourceCheckedSimple s=some b) :
    (allNames s).Nodup ∧ sourceAllPreserve s=true ∧ b=genBlock s := by
  unfold sourceCheckedSimple at h
  split at h
  · rename_i he
    have hv : (allNames s).Nodup ∧ sourceAllPreserve s=true := by simpa using he
    exact ⟨hv.1,hv.2,source_simple_shape _ _ h⟩
  · cases h

#print axioms source_rule_preserves_sound
#print axioms source_all_preserves_sound
#print axioms source_checked_shape
end RustRec
