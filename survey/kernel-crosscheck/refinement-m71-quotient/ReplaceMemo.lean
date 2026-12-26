import LetTypedReplace
namespace RustZeta
open Lean4Lean RustApp
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def allocatedCheck : RValue→Bool
  | .localV _ | .sort .. | .const ..=>true
  | .app i f a=>allocatedCheck f && allocatedCheck a && decide (vid f<i ∧ vid a<i)
theorem checked_alloc (v : RValue) (h : allocatedCheck v=true) : Allocated v := by
  induction v with
  | localV i=>exact .localV i
  | sort i l=>exact .sort i l
  | const i n ls=>exact .const i n ls
  | app i f a ihf iha =>
    simp [allocatedCheck] at h
    exact .app (ihf h.1.1) (iha h.1.2) h.2.1 h.2.2

abbrev ValueDb := Nat→Option RValue
structure ReplaceState where
  pairs : List Binding
  memo : List (Nat × VExpr)

def memGet (memo : List (Nat × VExpr)) (i : Nat) : Option VExpr :=
  (memo.find? fun p=>p.1=i).map Prod.snd

theorem mem_get_member (memo : List (Nat × VExpr)) (i : Nat) (v : VExpr)
    (h : memGet memo i=some v) : (i,v)∈memo := by
  unfold memGet at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p,hp,he⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  have hk := List.find?_some hp
  simp at hk
  subst i;subst v
  exact hm

def MemoValid (db : ValueDb) (locals : Locals) (s : ReplaceState) : Prop :=
  ∀ i out, (i,out)∈s.memo →
    ∃ v, db i=some v ∧ Allocated v ∧ readV (replacedLocals s.pairs locals) v=some out

def bindReplace (noneId x : Nat) (a : VExpr) (s : ReplaceState) : ReplaceState :=
  if parseApp ExactReplace.bindRust ReplaceGrammar.bindRust && decide (x≠noneId) then
    ⟨s.pairs++[(x,a)],[]⟩
  else s

theorem bind_replace_valid (db : ValueDb) (locals : Locals) (noneId x : Nat) (a : VExpr)
    (s : ReplaceState) (h : MemoValid db locals s) :
    MemoValid db locals (bindReplace noneId x a s) := by
  simp only [bindReplace,source_bind,Bool.true_and]
  split
  · intro i out hm; cases hm
  · exact h

def cacheEligible (noneId : Nat) (s : ReplaceState) (v : RValue) : Bool :=
  !skipReplace noneId s.pairs v && match v with | .app ..=>true | _=>false

/-- Source root done memo (full exact V identity) with same binding pairs;
miss recursion separately proved by replace_view_sound. Native FxHashMap
allocation/hash implementation and child-cache mutation are not modeled. -/
def replaceMemoStep (db : ValueDb) (locals : Locals) (noneId : Nat) (s : ReplaceState) (i : Nat) :
    Option (VExpr × ReplaceState) :=
  if parseApp ExactReplace.prefixRust ReplaceGrammar.prefixRust &&
    parseApp ExactReplace.suffixRust ReplaceGrammar.suffixRust then
    (db i).bind fun v =>
      if vid v=i && allocatedCheck v then
        if cacheEligible noneId s v then
          match memGet s.memo i with
          | some out=>some (out,s)
          | none=>(sourceReplace noneId s.pairs locals v).map fun out=>(out,⟨s.pairs,(i,out)::s.memo⟩)
        else (sourceReplace noneId s.pairs locals v).map fun out=>(out,s)
      else none
  else none

theorem replace_memo_step_sound (db : ValueDb) (locals : Locals) (noneId i : Nat)
    (s next : ReplaceState) (out : VExpr) (h : MemoValid db locals s)
    (hs : replaceMemoStep db locals noneId s i=some (out,next)) :
    (∃ v, db i=some v ∧ readV (replacedLocals s.pairs locals) v=some out) ∧
    MemoValid db locals next := by
  simp only [replaceMemoStep,source_replace_prefix,source_replace_suffix,Bool.and_self,↓reduceIte,Option.bind_eq_some_iff] at hs
  obtain ⟨v,hv,hr⟩ := hs
  split at hr
  · rename_i hc
    have ha : Allocated v := checked_alloc _ (by simpa using (Bool.and_eq_true_iff.mp hc).2)
    split at hr
    · cases hget : memGet s.memo i with
      | some val =>
        rw [hget] at hr
        cases hr
        obtain ⟨v',hv',_,hread⟩ := h _ _ (mem_get_member _ _ _ hget)
        exact ⟨⟨v',hv',hread⟩,h⟩
      | none =>
        rw [hget] at hr
        rw [Option.map_eq_some_iff] at hr
        obtain ⟨val,hval,hpair⟩ := hr
        cases hpair
        have hr := (source_replace_sound _ _ _ _ ha).symm.trans hval
        refine ⟨⟨v,hv,hr⟩,?_⟩
        intro j r hm
        simp only [List.mem_cons] at hm
        rcases hm with he|hm
        · cases he
          exact ⟨v,hv,ha,hr⟩
        · exact h _ _ hm
    · rw [Option.map_eq_some_iff] at hr
      obtain ⟨val,hval,hpair⟩ := hr
      cases hpair
      exact ⟨⟨v,hv,(source_replace_sound _ _ _ _ ha).symm.trans hval⟩,h⟩
  · cases hr

inductive ReplaceReach (db : ValueDb) (locals : Locals) : ReplaceState→Prop where
  | empty : ReplaceReach db locals ⟨[],[]⟩
  | bind {s} (noneId x a) : ReplaceReach db locals s→
      ReplaceReach db locals (bindReplace noneId x a s)
  | step {s next noneId i out} :
      ReplaceReach db locals s→ replaceMemoStep db locals noneId s i=some (out,next)→
      ReplaceReach db locals next

theorem reachable_replace_valid (db : ValueDb) (locals : Locals) (s : ReplaceState)
    (h : ReplaceReach db locals s) : MemoValid db locals s := by
  induction h with
  | empty=>intro i out hm;cases hm
  | bind _ _ _ _ ih=>exact bind_replace_valid _ _ _ _ _ _ ih
  | step _ hs ih=>exact (replace_memo_step_sound _ _ _ _ _ _ _ ih hs).2

#print axioms checked_alloc
#print axioms mem_get_member
#print axioms bind_replace_valid
#print axioms replace_memo_step_sound
#print axioms reachable_replace_valid
end RustZeta
