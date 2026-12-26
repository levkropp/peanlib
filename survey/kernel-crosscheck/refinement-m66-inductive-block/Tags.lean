import Substitution
import ExactCheck
import CheckGrammar
namespace RustCheck
open RustConst RustScope KernelLevels
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem source_tag_of : parseCommented ExactCheck.tagOf CheckGrammar.tagOf=true := by rfl
theorem source_tag_query : parseCommented ExactCheck.tagQuery CheckGrammar.tagQuery=true := by rfl
theorem source_answers : parseCommented ExactCheck.tagAnswers CheckGrammar.tagAnswers=true := by rfl
theorem source_replace : parseCommented ExactCheck.tagReplace CheckGrammar.tagReplace=true := by rfl
theorem source_check_v : parseCommented ExactCheck.checkV CheckGrammar.checkV=true := by rfl
theorem source_checked_before : parseCommented ExactCheck.checkedBefore CheckGrammar.checkedBefore=true := by rfl
theorem source_check_miss : parseCommented ExactCheck.checkMiss CheckGrammar.checkMiss=true := by rfl
theorem source_keep_check : parseCommented ExactCheck.keepCheck CheckGrammar.keepCheck=true := by rfl
theorem source_checked_tag : parseCommented ExactCheck.checkedTag CheckGrammar.checkedTag=true := by rfl
theorem source_unchecked : parseCommented ExactCheck.unchecked CheckGrammar.unchecked=true := by rfl
theorem source_query : parseCommented ExactCheck.query CheckGrammar.query=true := by rfl
theorem source_clear : parseCommented ExactCheck.clearMemo CheckGrammar.clearMemo=true := by rfl

abbrev Tag := Nat
def unchecked : Tag := 4294967295
def queryTag : Tag := 4294967294
def emptyTag : Tag := 0
def ofCheck (scopedUsed : Bool) (paramsId : Nat) : Tag := if scopedUsed then paramsId else emptyTag
def ofQuery : Tag := queryTag

def answers (tag : Tag) (query : Bool) (paramsId : Nat) : Option Bool :=
  if tag=unchecked then none
  else if tag=queryTag then if query then some false else none
  else if tag=emptyTag then some false
  else if tag=paramsId then some true else none

def replaces (now old : Tag) : Bool := decide (now≠queryTag ∨ old=unchecked)

theorem unchecked_no_answer (q : Bool) (p : Nat) : answers unchecked q p=none := by simp [answers]
theorem query_never_declaration (p : Nat) : answers queryTag false p=none := by simp [answers,queryTag,unchecked]
theorem empty_answers_all (q : Bool) (p : Nat) : answers emptyTag q p=some false := by simp [answers,emptyTag,queryTag,unchecked]
theorem scoped_answer_exact (t : Tag) (q : Bool) (p : Nat) (h : answers t q p=some true) :
    t=p ∧ t≠unchecked ∧ t≠queryTag ∧ t≠emptyTag := by
  unfold answers at h
  split at h
  · cases h
  · rename_i hu
    split at h
    · split at h <;> cases h
    · rename_i hq
      split at h
      · cases h
      · rename_i he
        split at h
        · exact ⟨by assumption,hu,hq,he⟩
        · cases h

theorem query_no_replace_decl (old : Tag) (h : old≠unchecked) : replaces queryTag old=false := by
  simp [replaces,h]

/-- Exact numeric collisions with reserved tags cannot let a scopedUsed declaration
answer an unrelated declaration; they suppress answers or allow query only.
The EMPTY case needs independent semantic no-scope-on-empty lemma. -/
theorem scoped_tag_declaration (p p' : Nat) (hn : p≠emptyTag) (b : Bool)
    (h : answers (ofCheck true p) false p'=some b) : b=true ∧ p=p' := by
  by_cases hu : p=unchecked
  · simp [ofCheck,answers,hu] at h
  · by_cases hq : p=queryTag
    · simp [ofCheck,answers,hq] at h
    · by_cases hp : p=p'
      · subst p'
        simp [ofCheck,answers,hu,hq,hn] at h
        exact ⟨h,rfl⟩
      · simp [ofCheck,answers,hu,hq,hn,hp] at h

structure Request where
  query : Bool
  paramsId : Nat
  mode : Safety
  block : List Nat
deriving DecidableEq

/-- Fresh declaration check may be portable to query (universe scope bypassed)
or to declarations with exactly the same parameter list if scope was used.
Safety/block effects require identical safety+block context and are not memoized. -/
def Portable (original later : Request) (scp mode : Bool) : Prop :=
  (original.query=true→later.query=true) ∧
  (scp=true→later.query=true ∨ later.paramsId=original.paramsId) ∧
  (mode=true→later.mode=original.mode ∧ later.block=original.block)

def tagFor (req : Request) (scopedUsed : Bool) : Tag :=
  if req.query then ofQuery else ofCheck scopedUsed req.paramsId

/-- Memo tags derived from successful fresh checks. Ignore a scope mark with
empty semantic universe list only if the underlying scope requirements proved
no parameters were used. This premise is discharged for level events separately. -/
theorem hit_portable (orig later : Request) (scopedUsed : Bool) (b : Bool)
    (emptyGuard : scopedUsed=true→orig.query=false→orig.paramsId≠emptyTag)
    (h : answers (tagFor orig scopedUsed) later.query later.paramsId=some b) :
    Portable orig later scopedUsed false := by
  refine ⟨?_,?_,by simp⟩
  · intro hq
    simp [tagFor,hq,ofQuery,answers,queryTag,unchecked] at h
    exact h.1
  · intro hs
    by_cases hq : later.query=true
    · exact .inl hq
    · right
      have laterFalse : later.query=false := Bool.eq_false_iff.mpr hq
      have origFalse : orig.query=false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        simp [tagFor,eq,ofQuery,laterFalse,query_never_declaration] at h
      have hf : answers (ofCheck true orig.paramsId) false later.paramsId=some b := by
        simpa [tagFor,origFalse,hs,laterFalse] using h
      exact (scoped_tag_declaration _ _ (emptyGuard hs origFalse) _ hf).2.symm

#print axioms source_tag_of
#print axioms source_tag_query
#print axioms source_answers
#print axioms source_replace
#print axioms source_check_v
#print axioms source_checked_before
#print axioms source_check_miss
#print axioms source_keep_check
#print axioms source_checked_tag
#print axioms source_unchecked
#print axioms source_query
#print axioms source_clear
#print axioms unchecked_no_answer
#print axioms query_never_declaration
#print axioms empty_answers_all
#print axioms scoped_answer_exact
#print axioms query_no_replace_decl
#print axioms scoped_tag_declaration
#print axioms hit_portable
end RustCheck
