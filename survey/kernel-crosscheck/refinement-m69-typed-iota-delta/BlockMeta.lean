import IndSource
import SameModel
namespace RustInd
open Lean4Lean RustApp RustSame
set_option maxHeartbeats 8000000

structure CVal where
  name : Name
  lparams : List Name
  ty : VExpr
deriving DecidableEq
structure IndVal where
  cval : CVal
  numParams : Nat
  numIndices : Nat
  all : List Name
  ctors : List Name
  numNested : Nat
  isRec : Bool
  isUnsafe : Bool
  isReflexive : Bool
deriving DecidableEq
structure CtorVal where
  cval : CVal
  induct : Name
  cidx : Nat
  numParams : Nat
  numFields : Nat
  isUnsafe : Bool
deriving DecidableEq
structure Rule where
  ctor : Name
  nfields : Nat
  rhs : VExpr
deriving DecidableEq
structure RecVal where
  cval : CVal
  all : List Name
  numParams : Nat
  numIndices : Nat
  numMotives : Nat
  numMinors : Nat
  k : Bool
  isUnsafe : Bool
  rules : List Rule
deriving DecidableEq
inductive Constant where
  | ind : IndVal→Constant
  | ctor : CtorVal→Constant
  | recursor : RecVal→Constant
deriving DecidableEq

def Constant.name : Constant→Name
  | .ind x=>x.cval.name
  | .ctor x=>x.cval.name
  | .recursor x=>x.cval.name

def sameCVal (a b : CVal) : Bool :=
  decide (a.name=b.name ∧ a.lparams=b.lparams) && readSame a.ty b.ty

theorem same_cval_exact (a b : CVal) : sameCVal a b=true ↔ a=b := by
  cases a;cases b
  simp [sameCVal,read_same_exact,and_assoc]

def sameRule (a b : Rule) : Bool :=
  decide (a.ctor=b.ctor ∧ a.nfields=b.nfields) && readSame a.rhs b.rhs
theorem same_rule_exact (a b : Rule) : sameRule a b=true ↔ a=b := by
  cases a;cases b
  simp [sameRule,read_same_exact,and_assoc]

def sameRules : List Rule→List Rule→Bool
  | [],[]=>true
  | a::as,b::bs=>sameRule a b && sameRules as bs
  | _,_=>false
theorem same_rules_exact (a b : List Rule) : sameRules a b=true ↔ a=b := by
  induction a generalizing b <;> cases b <;> simp_all [sameRules,same_rule_exact]

/-- Exact native metadata comparison in the admitted independent readback:
all flags/ordered lists/parameters/indices/field counts/rule rhs included.
Term equality is alpha-erased exact VExpr equality, not weakened type only. -/
def sameConstant : Constant→Constant→Bool
  | .ind a,.ind b=>sameCVal a.cval b.cval &&
    decide (a.numParams=b.numParams ∧ a.numIndices=b.numIndices ∧ a.all=b.all ∧
      a.ctors=b.ctors ∧ a.numNested=b.numNested ∧ a.isRec=b.isRec ∧
      a.isUnsafe=b.isUnsafe ∧ a.isReflexive=b.isReflexive)
  | .ctor a,.ctor b=>sameCVal a.cval b.cval &&
    decide (a.induct=b.induct ∧ a.cidx=b.cidx ∧ a.numParams=b.numParams ∧
      a.numFields=b.numFields ∧ a.isUnsafe=b.isUnsafe)
  | .recursor a,.recursor b=>sameCVal a.cval b.cval &&
    decide (a.all=b.all ∧ a.numParams=b.numParams ∧ a.numIndices=b.numIndices ∧
      a.numMotives=b.numMotives ∧ a.numMinors=b.numMinors ∧ a.k=b.k ∧ a.isUnsafe=b.isUnsafe) &&
    sameRules a.rules b.rules
  | _,_=>false

theorem same_constant_exact (a b : Constant) : sameConstant a b=true ↔ a=b := by
  cases a <;> cases b <;> simp only [sameConstant] <;> try simp
  all_goals
    try (rename_i a b;cases a;cases b;simp [same_cval_exact,same_rules_exact,and_assoc])

/-- Native difference scan requires every exported full declaration equals
a generated declaration and every generated name occurs in export. -/
def sourceSameBlock (made exported : List Constant) : Bool :=
  if parseApp ExactInd.sameBlockRust IndGrammar.sameBlockRust &&
    parseApp ExactInd.sameConstRust IndGrammar.sameConstRust &&
    parseApp ExactInd.sameCvalRust IndGrammar.sameCvalRust then
    exported.all (fun e=>made.any (fun m=>sameConstant m e)) &&
    made.all (fun m=>exported.any (fun e=>decide (e.name=m.name)))
  else false

def NameUnique (cs : List Constant) : Prop :=
  ∀ a∈cs,∀ b∈cs,a.name=b.name→a=b

theorem source_same_block_sound (made exported : List Constant)
    (unique : NameUnique made) (h : sourceSameBlock made exported=true) :
    (∀ e,e∈exported→e∈made) ∧ (∀ m,m∈made→m∈exported) := by
  simp only [sourceSameBlock,source_same_block,source_same_const,source_same_cval,Bool.and_self,
    ↓reduceIte,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  have em : ∀ e,e∈exported→e∈made := by
    intro e he
    obtain ⟨g,hg,hs⟩ := h.1 e he
    rw [←(same_constant_exact _ _).mp hs]
    exact hg
  refine ⟨em,?_⟩
  intro m hm
  obtain ⟨e,he,hn⟩ := h.2 m hm
  have heq := unique e (em e he) m hm hn
  exact heq ▸ he

#print axioms same_cval_exact
#print axioms same_rule_exact
#print axioms same_rules_exact
#print axioms same_constant_exact
#print axioms source_same_block_sound
end RustInd
