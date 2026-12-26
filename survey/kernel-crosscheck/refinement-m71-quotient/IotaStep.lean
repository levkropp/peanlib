import IotaSource
import ShapeLink
import EvalSpine
namespace RustIota
open Lean4Lean RustRec RustInd RustEval RustApp
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def firstIndex (r : RecVal) : Nat := r.numParams+r.numMotives+r.numMinors
def majorIndex (r : RecVal) : Nat := firstIndex r+r.numIndices

theorem ordinary_first (s : SimpleSig) : firstIndex (genRec s)=s.ctors.length+1 := by
  change 0+1+s.ctors.length=s.ctors.length+1
  omega
theorem ordinary_major (s : SimpleSig) : majorIndex (genRec s)=s.ctors.length+1 := by
  change firstIndex (genRec s)+0=s.ctors.length+1
  rw [ordinary_first]

structure IotaPlan where
  ordinal : Nat
  ctor : SimpleCtor
  preArgs : List VExpr
  fields : List VExpr
  tail : List VExpr
deriving DecidableEq

/-- Exact source ordinary branch with existing constructor major: no K,
structure expansion, literal conversion, nested/indexed or quotient
routes are admitted. Restrict rule lookup to native small scan size <=16;
raw physical major/head/argument/declaration readback remains separate. -/
def selectPlan (s : SimpleSig) (args : List VExpr) : Option IotaPlan := do
  if s.ctors.length>16 then none else
  let major ← args[majorIndex (genRec s)]?
  let (head,revFields):=rawSpine major
  let .const c [] ← some head | none
  let (ctr,j) ← s.ctors.zipIdx.find? (fun p=>p.1.name==c)
  let fields:=revFields.reverse
  if fields.length=ctr.arity then
    some ⟨j,ctr,args.take (firstIndex (genRec s)),fields,args.drop (majorIndex (genRec s)+1)⟩
  else none

theorem select_plan_sound (s : SimpleSig) (args : List VExpr) (p : IotaPlan)
    (h : selectPlan s args=some p) :
    (p.ctor,p.ordinal)∈s.ctors.zipIdx ∧ p.fields.length=p.ctor.arity ∧
    p.preArgs=args.take (s.ctors.length+1) ∧ p.tail=args.drop (s.ctors.length+2) ∧
    args[s.ctors.length+1]?=some (apps (.const p.ctor.name []) p.fields) := by
  unfold selectPlan at h
  split at h
  · cases h
  · rw [ordinary_major,ordinary_first] at h
    cases hm : args[s.ctors.length+1]? with
    | none => simp [hm] at h
    | some major =>
      rw [hm] at h
      change (match (rawSpine major).1 with
        | .const c []=> (s.ctors.zipIdx.find? (fun p=>p.1.name==c)).bind fun ctr=>
          if (rawSpine major).2.reverse.length=ctr.1.arity then
            some ⟨ctr.2,ctr.1,args.take (s.ctors.length+1),(rawSpine major).2.reverse,
              args.drop (s.ctors.length+1+1)⟩ else none
        | _=>none)=some p at h
      cases hp : rawSpine major with
      | mk hd fs =>
        rw [hp] at h
        cases hd <;> simp only at h
        all_goals try (cases h)
        case const nm us =>
          cases us with
          | cons u us=>cases h
          | nil=>
            change ((s.ctors.zipIdx.find? (fun p=>p.1.name==nm)).bind fun (ctr,j)=>
              if fs.reverse.length=ctr.arity then
                some ⟨j,ctr,args.take (s.ctors.length+1),fs.reverse,args.drop (s.ctors.length+1+1)⟩ else none)=some p at h
            rw [Option.bind_eq_some_iff] at h
            obtain ⟨⟨ctr,j⟩,hc,hh⟩ := h
            by_cases hlen : fs.reverse.length=ctr.arity
            · simp only [hlen,↓reduceIte] at hh
              cases hh
              have hname : ctr.name=nm := by
                have := List.find?_some (p:=fun p : SimpleCtor × Nat=>p.1.name==nm) hc
                simpa using this
              refine ⟨List.mem_of_find?_eq_some hc,hlen,rfl,by rfl,?_⟩
              have hraw := raw_spine_exact major
              rw [hp] at hraw
              simp only at hraw
              rw [hname,hraw]
            · simp only [hlen,↓reduceIte] at hh
              cases hh

def assembled (p : IotaPlan) : List VExpr := p.preArgs++p.fields++p.tail

/-- Source exact RHS application assembly. Closed rule body and supplied
universe arguments must correspond to independently checked generated
block. Source literal/eta/K/quot branches fail closed in selectPlan. -/
def sourceOrdinaryIota (s : SimpleSig) (us : List VLevel) (args : List VExpr) : Option VExpr :=
  if parseApp ExactIota.reduceARust IotaGrammar.reduceARust &&
      parseApp ExactIota.reduceBRust IotaGrammar.reduceBRust &&
      parseApp ExactIota.firstRust IotaGrammar.firstRust &&
      parseApp ExactIota.majorRust IotaGrammar.majorRust &&
      parseApp ExactIota.indexRust IotaGrammar.indexRust then
    if us.length=1 then (selectPlan s args).map fun p=>
      apps ((ruleRhs s p.ordinal p.ctor).instL us) (assembled p)
    else none
  else none

theorem source_iota_exact (s : SimpleSig) (us : List VLevel) (args : List VExpr) (out : VExpr)
    (h : sourceOrdinaryIota s us args=some out) :
    us.length=1 ∧ ∃ p,selectPlan s args=some p ∧
      (genRec s).rules[p.ordinal]?=some (genRule s p.ordinal p.ctor) ∧
      out=apps ((ruleRhs s p.ordinal p.ctor).instL us) (assembled p) := by
  simp only [sourceOrdinaryIota,source_reduce_A,source_reduce_B,source_first,source_major,source_rule_index,
    Bool.and_self,↓reduceIte] at h
  split at h
  · rename_i hu
    rw [Option.map_eq_some_iff] at h
    obtain ⟨p,hp,he⟩ := h
    have hmember := (select_plan_sound _ _ _ hp).1
    have hj : s.ctors[p.ordinal]?=some p.ctor := List.mk_mem_zipIdx_iff_getElem?.mp hmember
    have hi := (List.getElem?_eq_some_iff.mp hj).1
    have hget : (s.ctors[p.ordinal]'hi)=p.ctor := (List.getElem?_eq_some_iff.mp hj).2
    have hg := generated_rule_at s ⟨p.ordinal,hi⟩
    simp only [hget] at hg
    exact ⟨hu,p,hp,hg,he.symm⟩
  · cases h

#print axioms ordinary_first
#print axioms ordinary_major
#print axioms select_plan_sound
#print axioms source_iota_exact
end RustIota
