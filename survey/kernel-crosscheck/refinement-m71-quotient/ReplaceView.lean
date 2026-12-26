import ZetaTyping
namespace RustZeta
open Lean4Lean RustEval RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Source value-ID-labelled application/leaf fragment. A named local's ID
is its allocation identity, not a de Bruijn index. Closure/binder/projection
replacement cases remain unadmitted until their source readback is linked. -/
inductive RValue where
  | localV : Nat→RValue
  | sort : Nat→VLevel→RValue
  | const : Nat→Name→List VLevel→RValue
  | app : Nat→RValue→RValue→RValue

def vid : RValue→Nat
  | .localV i=>i
  | .sort i _=>i
  | .const i _ _=>i
  | .app i _ _=>i

def support : RValue→List Nat
  | .localV i=>[i]
  | .sort .. | .const ..=>[]
  | .app _ f a=>support f++support a

def Older (v : RValue) : Prop := ∀ i∈support v,i≤vid v

theorem local_older (i : Nat) : Older (.localV i) := by simp [Older,support,vid]
theorem sort_older (i : Nat) (l : VLevel) : Older (.sort i l) := by simp [Older,support]
theorem const_older (i : Nat) (n : Name) (ls : List VLevel) : Older (.const i n ls) := by simp [Older,support]
theorem app_older (i : Nat) (f a : RValue)
    (hf : Older f) (ha : Older a) (ifresh : vid f<i) (afresh : vid a<i) :
    Older (.app i f a) := by
  intro k hk
  simp [support] at hk
  change k≤i
  rcases hk with h|h
  · exact Nat.le_trans (hf _ h) (Nat.le_of_lt ifresh)
  · exact Nat.le_trans (ha _ h) (Nat.le_of_lt afresh)

inductive Allocated : RValue→Prop where
  | localV (i) : Allocated (.localV i)
  | sort (i l) : Allocated (.sort i l)
  | const (i n us) : Allocated (.const i n us)
  | app {i f a} : Allocated f→Allocated a→vid f<i→vid a<i→Allocated (.app i f a)

theorem allocation_older (v : RValue) (h : Allocated v) : Older v := by
  induction h with
  | localV i=>exact local_older i
  | sort i l=>exact sort_older i l
  | const i n ls=>exact const_older i n ls
  | app hf ha hfi hai ihf iha=>exact app_older _ _ _ ihf iha hfi hai

abbrev Binding := Nat × VExpr
abbrev Locals := Nat→Option VExpr

def firstBound (noneId : Nat) (ps : List Binding) : Nat :=
  ps.foldl (fun m p=>min m p.1) noneId

theorem fold_min_le_start (noneId : Nat) (ps : List Binding) :
    firstBound noneId ps≤noneId := by
  induction ps generalizing noneId with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change firstBound (min noneId p.1) ps≤noneId
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem first_bound_le_member (noneId : Nat) (ps : List Binding) (i : Nat) (v : VExpr)
    (h : (i,v)∈ps) : firstBound noneId ps≤i := by
  induction ps generalizing noneId with
  | nil => cases h
  | cons p ps ih =>
    change firstBound (min noneId p.1) ps≤i
    simp only [List.mem_cons] at h
    cases h with
    | inl e => subst p; exact Nat.le_trans (fold_min_le_start _ _) (Nat.min_le_right _ _)
    | inr h => exact ih _ h

/-- Reverse lookup exactly matches Bound.pairs.iter().rev().find. The
replacement expression has already been independently read back and is
not recursively substituted again. -/
def lastBinding (ps : List Binding) (i : Nat) : Option VExpr :=
  ((ps.reverse.find? fun p=>p.1=i).map Prod.snd)

theorem last_binding_member (ps : List Binding) (i : Nat) (v : VExpr)
    (h : lastBinding ps i=some v) : (i,v)∈ps := by
  unfold lastBinding at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p,hp,he⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  have hkey := List.find?_some hp
  simp at hkey
  subst i;subst v
  simpa using hm

def replacedLocals (ps : List Binding) (locals : Locals) (i : Nat) : Option VExpr :=
  (lastBinding ps i).orElse fun _=>locals i

def readV (locals : Locals) : RValue→Option VExpr
  | .localV i=>locals i
  | .sort _ l=>some (.sort l)
  | .const _ n ls=>some (.const n ls)
  | .app _ f a=>do pure (.app (←readV locals f) (←readV locals a))

theorem readV_agree (a b : Locals) (v : RValue)
    (h : ∀ i∈support v,a i=b i) : readV a v=readV b v := by
  induction v with
  | localV i=> exact h i (by simp [support])
  | sort i l=>rfl
  | const i n ls=>rfl
  | app i f a ihf iha =>
    have hf : ∀ j∈support f, _ := fun j hj=>h j (by simp [support,hj])
    have ha : ∀ j∈support a, _ := fun j hj=>h j (by simp [support,hj])
    simp only [readV,ihf hf,iha ha]

theorem no_old_binding (noneId : Nat) (ps : List Binding) (locals : Locals) (i : Nat)
    (h : i<firstBound noneId ps) : replacedLocals ps locals i=locals i := by
  unfold replacedLocals
  cases he : lastBinding ps i with
  | none => rfl
  | some v =>
    have hm := first_bound_le_member noneId _ _ _ (last_binding_member _ _ _ he)
    omega

theorem older_shortcut (noneId : Nat) (ps : List Binding) (locals : Locals) (v : RValue)
    (h : Allocated v) (ha : vid v<firstBound noneId ps) :
    readV (replacedLocals ps locals) v=readV locals v := by
  apply readV_agree
  intro i hi
  exact no_old_binding _ _ _ _ (Nat.lt_of_le_of_lt (allocation_older _ h _ hi) ha)

theorem closed_shortcut (ps : List Binding) (locals : Locals) (v : RValue)
    (h : support v=[]) : readV (replacedLocals ps locals) v=readV locals v := by
  apply readV_agree
  intro i hi
  rw [h] at hi
  cases hi

/-- Native source early skip/open/first guards and local reverse lookup,
followed by exact application recursion, for the admitted fragment. -/
def skipReplace (noneId : Nat) (ps : List Binding) (v : RValue) : Bool :=
  ps.isEmpty || (support v).isEmpty || vid v<firstBound noneId ps

theorem skip_replace_sound (noneId : Nat) (ps : List Binding) (locals : Locals) (v : RValue)
    (h : Allocated v) (hs : skipReplace noneId ps v=true) :
    readV locals v=readV (replacedLocals ps locals) v := by
  simp only [skipReplace,Bool.or_eq_true,List.isEmpty_iff,decide_eq_true_eq] at hs
  rcases hs with (he|hc)|ho
  · subst ps
    have q : replacedLocals [] locals=locals := by funext j; rfl
    rw [q]
  · exact (closed_shortcut _ _ _ hc).symm
  · exact (older_shortcut _ _ _ _ h ho).symm

def replaceView (noneId : Nat) (ps : List Binding) (locals : Locals) : RValue→Option VExpr
  | .localV i =>
    if skipReplace noneId ps (.localV i) then locals i else replacedLocals ps locals i
  | .app i f a=>
    if skipReplace noneId ps (.app i f a) then readV locals (.app i f a)
    else do pure (.app (←replaceView noneId ps locals f) (←replaceView noneId ps locals a))
  | .sort _ l=>some (.sort l)
  | .const _ n ls=>some (.const n ls)

theorem replace_view_sound (noneId : Nat) (ps : List Binding) (locals : Locals) (v : RValue)
    (h : Allocated v) : replaceView noneId ps locals v=readV (replacedLocals ps locals) v := by
  induction h with
  | localV i =>
    unfold replaceView
    split
    · exact skip_replace_sound _ _ _ _ (.localV i) (by assumption)
    · rfl
  | sort i l=>rfl
  | const i n us=>rfl
  | app hf ha hfi hai ihf iha =>
    unfold replaceView
    split
    · exact skip_replace_sound _ _ _ _ (.app hf ha hfi hai) (by assumption)
    · simp only [readV,ihf,iha]

#print axioms allocation_older
#print axioms first_bound_le_member
#print axioms last_binding_member
#print axioms older_shortcut
#print axioms closed_shortcut
#print axioms replace_view_sound
end RustZeta
