import IndSource
import EvalSpine
namespace RustInd
open Lean4Lean RustEval RustApp
set_option maxHeartbeats 8000000
/-- Independent structural constant occurrence over the admitted readback.
No claim about raw source DAG traversal beyond exact supplied readback. -/
def namesOf : VExpr→List Name
  | .const n _=>[n]
  | .app f a | .lam f a | .forallE f a=>namesOf f++namesOf a
  | _=>[]

def hasInd (ns : List Name) (e : VExpr) : Bool :=
  (namesOf e).any (fun n=>ns.contains n)
def NoInd (ns : List Name) (e : VExpr) : Prop :=
  ∀ n∈namesOf e,n∉ns

theorem no_ind_exact (ns : List Name) (e : VExpr) : hasInd ns e=false ↔ NoInd ns e := by
  simp [hasInd,NoInd,List.any_eq_false]

structure IndSig where
  head : VExpr
  params : List VExpr
  indices : Nat
def underSig (s : IndSig) : IndSig := {s with params:=s.params.map VExpr.lift}

def validApp (names : List Name) (s : IndSig) (e : VExpr) : Bool :=
  let sp:=rawSpine e
  let args:=sp.2.reverse
  decide (sp.1=s.head ∧ args.length=s.params.length+s.indices ∧
    args.take s.params.length=s.params) &&
    (args.drop s.params.length).all (fun a=>!hasInd names a)

def ValidIndApp (names : List Name) (s : IndSig) (e : VExpr) : Prop :=
  ∃ indices : List VExpr,indices.length=s.indices ∧
    e=apps s.head (s.params++indices) ∧ ∀ i∈indices,NoInd names i

theorem valid_app_sound (names : List Name) (s : IndSig) (e : VExpr) (h : validApp names s e=true) :
    ValidIndApp names s e := by
  unfold validApp at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true] at h
  obtain ⟨⟨hh,hlen,hpref⟩,hn⟩ := h
  let args := (rawSpine e).2.reverse
  let after := args.drop s.params.length
  refine ⟨after,?_,?_,?_⟩
  · simp [after,args,List.length_drop,hlen]
  · have hr := raw_spine_exact e
    change apps (rawSpine e).1 args=e at hr
    have ha : s.params++after=args := by
      rw [←hpref]
      exact List.take_append_drop _ _
    rw [ha]
    rw [hh] at hr
    exact hr.symm
  · intro i hi
    exact (no_ind_exact _ _).mp (by simpa using hn i hi)

/-- Ordinary, nonnested, readback-normal positive syntax.
Source opens a fresh local in the Pi case. De Bruijn interpretation lifts
the uniform parameters under it. No general WHNF conversion claimed. -/
inductive StrictPositive (names : List Name) : IndSig→VExpr→Prop where
  | absent {s e} : NoInd names e→StrictPositive names s e
  | pi {s d b} : NoInd names d→StrictPositive names (underSig s) b→StrictPositive names s (.forallE d b)
  | recursive {s e} : ValidIndApp names s e→StrictPositive names s e

def positive (names : List Name) (s : IndSig) (e : VExpr) : Bool :=
  if !hasInd names e then true else
  match e with
  | .forallE d b=>!hasInd names d && positive names (underSig s) b
  | _=>validApp names s e

theorem positive_sound (names : List Name) (s : IndSig) (e : VExpr) (h : positive names s e=true) :
    StrictPositive names s e := by
  induction e generalizing s with
  | forallE d b hd hb =>
    unfold positive at h
    by_cases hocc : hasInd names (.forallE d b)=false
    · exact .absent ((no_ind_exact _ _).mp hocc)
    · simp [hocc] at h
      exact .pi ((no_ind_exact _ _).mp h.1) (hb _ h.2)
  | bvar | sort | const | app | lam =>
    unfold positive at h
    split at h
    · rename_i hh
      exact .absent ((no_ind_exact _ _).mp (by simpa using hh))
    · exact .recursive (valid_app_sound _ _ _ h)

def sourcePositive (names : List Name) (s : IndSig) (e : VExpr) : Bool :=
  if parseApp ExactInd.positiveRust IndGrammar.positiveRust &&
    parseApp ExactInd.validRust IndGrammar.validRust &&
    parseApp ExactInd.validAnyRust IndGrammar.validAnyRust &&
    parseApp ExactInd.occRust IndGrammar.occRust &&
    parseApp ExactInd.namesRust IndGrammar.namesRust &&
    parseApp ExactInd.piRust IndGrammar.piRust then positive names s e else false

theorem source_positive_sound (names : List Name) (s : IndSig) (e : VExpr)
    (h : sourcePositive names s e=true) : StrictPositive names s e := by
  simp [sourcePositive,source_positive,source_valid_app,source_valid_any,source_occ,source_names,source_pi] at h
  exact positive_sound _ _ _ h

#print axioms no_ind_exact
#print axioms valid_app_sound
#print axioms positive_sound
#print axioms source_positive_sound
end RustInd
