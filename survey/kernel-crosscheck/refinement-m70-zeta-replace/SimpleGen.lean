import RecSource
import Binders
import IndFixtureTests
namespace RustRec
open Lean4Lean RustApp RustInd
set_option maxHeartbeats 8000000

/-- Ordinary single universe-zero Type, no parameters or indices, every
constructor field is a direct recursive occurrence of the same type.
This is a restricted declarative source-shaped generation algorithm. -/
structure SimpleCtor where
  name : Name
  arity : Nat
deriving DecidableEq
structure SimpleSig where
  typeName : Name
  recName : Name
  elimParam : Name
  ctors : List SimpleCtor
deriving DecidableEq

def self (s : SimpleSig) : VExpr := .const s.typeName []
def selfFields (s : SimpleSig) (k : Nat) : List VExpr := List.replicate k (self s)
def ctorType (s : SimpleSig) (c : SimpleCtor) : VExpr :=
  wrapPi (selfFields s c.arity) (self s)
def motiveType (s : SimpleSig) : VExpr :=
  .forallE (self s) (.sort (.param 0))
def varsReverse (offset count : Nat) : List VExpr :=
  (List.range count).map fun i=>.bvar (offset+count-1-i)
def mkCtorApp (c : SimpleCtor) (offset : Nat) : VExpr :=
  apps (.const c.name []) (varsReverse offset c.arity)
def minorType (s : SimpleSig) (j : Nat) (c : SimpleCtor) : VExpr :=
  let k:=c.arity
  let ihTypes : List VExpr :=(List.range k).map fun i=>.app (.bvar (j+k+i)) (.bvar (k-1))
  let result : VExpr :=.app (.bvar (j+2*k)) (mkCtorApp c k)
  wrapPi (selfFields s k++ihTypes) result

def allMinors (s : SimpleSig) : List VExpr :=
  (s.ctors.zipIdx).map fun (c,j)=>minorType s j c
def prefixTypes (s : SimpleSig) : List VExpr := motiveType s::allMinors s
def recType (s : SimpleSig) : VExpr :=
  wrapPi (prefixTypes s++[self s]) (.app (.bvar (s.ctors.length+1)) (.bvar 0))

/-- Native rule generation uses all fields in original order, followed by
recursive results for each direct recursive field in the same order.
De Bruijn index arithmetic reads the exact motive and minor positions. -/
def recResult (s : SimpleSig) (k : Nat) (field : VExpr) : VExpr :=
  apps (.const s.recName [.param 0])
    ([.bvar (s.ctors.length+k)]++varsReverse k s.ctors.length++[field])
def ruleBody (s : SimpleSig) (j : Nat) (c : SimpleCtor) : VExpr :=
  let args:=varsReverse 0 c.arity
  apps (.bvar (c.arity+s.ctors.length-1-j)) (args++args.map (recResult s c.arity))
def ruleRhs (s : SimpleSig) (j : Nat) (c : SimpleCtor) : VExpr :=
  wrapLam (prefixTypes s++selfFields s c.arity) (ruleBody s j c)
def ruleType (s : SimpleSig) (c : SimpleCtor) : VExpr :=
  wrapPi (prefixTypes s++selfFields s c.arity)
    (.app (.bvar (s.ctors.length+c.arity)) (mkCtorApp c 0))
def genRule (s : SimpleSig) (j : Nat) (c : SimpleCtor) : Rule :=
  ⟨c.name,c.arity,ruleRhs s j c⟩

def genInd (s : SimpleSig) : IndVal :=
  ⟨⟨s.typeName,[],.sort (.succ .zero)⟩,0,0,[s.typeName],s.ctors.map SimpleCtor.name,0,
    s.ctors.any (fun c=>c.arity>0),false,false⟩
def genCtor (s : SimpleSig) (j : Nat) (c : SimpleCtor) : CtorVal :=
  ⟨⟨c.name,[],ctorType s c⟩,s.typeName,j,0,c.arity,false⟩
def genRec (s : SimpleSig) : RecVal :=
  ⟨⟨s.recName,[s.elimParam],recType s⟩,[s.typeName],0,0,1,s.ctors.length,false,false,
    (s.ctors.zipIdx).map fun (c,j)=>genRule s j c⟩
def genBlock (s : SimpleSig) : IndBlock :=
  ⟨[genInd s],s.ctors.zipIdx.map (fun (c,j)=>genCtor s j c),[genRec s]⟩

def sourceSimpleGen (s : SimpleSig) : Option IndBlock :=
  if parseApp ExactRec.runRust RecGrammar.runRust &&
    parseApp ExactRec.fieldsRust RecGrammar.fieldsRust &&
    parseApp ExactRec.infosARust RecGrammar.infosARust &&
    parseApp ExactRec.infosB1Rust RecGrammar.infosB1Rust &&
    parseApp ExactRec.infosB2Rust RecGrammar.infosB2Rust &&
    parseApp ExactRec.rulesRust RecGrammar.rulesRust &&
    parseApp ExactRec.declareRust RecGrammar.declareRust then some (genBlock s) else none

theorem source_simple_shape (s : SimpleSig) (b : IndBlock) (h : sourceSimpleGen s=some b) :
    b=genBlock s := by
  simp [sourceSimpleGen,source_run,source_fields,source_infos_A,source_infos_B1,source_infos_B2,source_rules,source_declare] at h
  exact h.symm

theorem rule_count_exact (s : SimpleSig) : (genRec s).rules.length=s.ctors.length := by
  simp [genRec]

theorem ctor_count_exact (s : SimpleSig) : (genBlock s).ctors.length=s.ctors.length := by
  simp [genBlock]

theorem vars_reverse_length (offset k : Nat) : (varsReverse offset k).length=k := by
  simp [varsReverse]

theorem vars_reverse_scope (offset k i : Nat) (hi : i<k) : offset+k-1-i<offset+k := by omega

theorem direct_fields_positive (s : SimpleSig) :
    StrictPositive [s.typeName] ⟨self s,[],0⟩ (self s) := by
  apply StrictPositive.recursive
  exact ⟨[],rfl,rfl,by simp⟩

#print axioms source_simple_shape
#print axioms rule_count_exact
#print axioms ctor_count_exact
#print axioms vars_reverse_length
#print axioms vars_reverse_scope
#print axioms direct_fields_positive
end RustRec
