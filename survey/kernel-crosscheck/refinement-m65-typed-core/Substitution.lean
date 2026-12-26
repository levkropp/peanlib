import Values
namespace RustConst
open RustScope KernelLevels RustLevelFlags SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Pinned helper spans include // comments only outside string literals.
Remove exactly these comments for the narrow source-language recognizer. -/
def strip : List Nat→Bool→List Nat
  | [],_ => []
  | 47::47::xs,false => strip xs true
  | 10::xs,true => 10::strip xs false
  | _::xs,true => strip xs true
  | x::xs,false => x::strip xs false

def parseCommented (a b : List Nat) : Bool := parse (strip a false) b

theorem source_mk_sub : parseCommented ExactConst.subRust ConstGrammar.subRust=true := by rfl
theorem source_subst : parseCommented ExactConst.substRust ConstGrammar.substRust=true := by rfl
theorem source_subst_list : parseCommented ExactConst.multipleRust ConstGrammar.multipleRust=true := by rfl
theorem source_instantiate : parseCommented ExactConst.instantiateRust ConstGrammar.instantiateRust=true := by rfl

structure Substitution where
  ps : List Nat
  values : List Level
deriving DecidableEq

def Substitution.Valid (s : Substitution) : Prop := s.ps.length=s.values.length

def makeSub (ps : List Nat) (values : List Level) : Option Substitution :=
  if parseCommented ExactConst.subRust ConstGrammar.subRust && decide (ps.length=values.length)
  then some ⟨ps,values⟩ else none

theorem make_sub_exact (ps : List Nat) (values : List Level) (s : Substitution)
    (h : makeSub ps values=some s) : s.ps=ps ∧ s.values=values ∧ s.Valid := by
  unfold makeSub at h
  rw [source_mk_sub] at h
  split at h
  · rename_i he
    cases h
    exact ⟨rfl,rfl,by simpa [Substitution.Valid] using he⟩
  · cases h

/-- Fast paths of actual subst_level, then the independently modeled recursive
instantiateLevel (meta=false), whose universal semantic theorem is upstream
stock-checked. The direct Param path uses the first matching index and getD. -/
def rawSub (s : Substitution) (l : Level) : Level :=
  if s.ps.isEmpty || !hasParam l then l
  else match l with
  | .param p =>
    match s.ps.findIdx? (· == p) with
    | some i => s.values[i]?.getD l
    | none => l
  | _ => instantiateLevel s.ps s.values false l

theorem with_nil (ρ : Values) (vs : List Level) : ρ.withParams [] vs=ρ := by
  cases ρ
  rfl

theorem raw_sub_sound (s : Substitution) (l : Level) (ρ : Values) :
    (rawSub s l).eval ρ=l.eval (ρ.withParams s.ps s.values) := by
  unfold rawSub
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with hp|hp
    · have he : s.ps=[] := by simpa using hp
      rw [he,with_nil]
    · exact (eval_noParam ρ s.ps s.values (by simpa using hp)).symm
  · cases l
    case param =>
      rename_i p hguard
      rw [Values.withParams,Level.eval]
      cases h : s.ps.findIdx? (· == p) with
      | none => simp [h,Level.eval]
      | some i => cases hv : s.values[i]? <;> simp [h,hv,Level.eval]
    all_goals exact instantiateLevel_right ρ s.ps s.values false _

def runSub (s : Substitution) (l : Level) : Option Level :=
  if parseCommented ExactConst.substRust ConstGrammar.substRust &&
    parseCommented ExactConst.instantiateRust ConstGrammar.instantiateRust then some (rawSub s l)
  else none

theorem actual_sub_sound (s : Substitution) (l out : Level) (h : runSub s l=some out) :
    ∀ ρ, out.eval ρ=l.eval (ρ.withParams s.ps s.values) := by
  simp [runSub,source_subst,source_instantiate] at h
  subst out
  exact raw_sub_sound _ _

def subList (s : Substitution) (ls : List Level) : List Level :=
  if s.ps.isEmpty || ls.isEmpty then ls else ls.map (rawSub s)

theorem sub_list_sound (s : Substitution) (ls : List Level) (ρ : Values) :
    (subList s ls).map (Level.eval ρ) = ls.map (Level.eval (ρ.withParams s.ps s.values)) := by
  unfold subList
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with hp|hp
    · have he : s.ps=[] := by simpa using hp
      rw [he,with_nil]
    · have he : ls=[] := by simpa using hp
      simp [he]
  · simp [List.map_map,Function.comp_def,raw_sub_sound]

def runSubList (s : Substitution) (ls : List Level) : Option (List Level) :=
  if parseCommented ExactConst.multipleRust ConstGrammar.multipleRust then some (subList s ls)
  else none

theorem actual_list_sound (s : Substitution) (ls out : List Level) (h : runSubList s ls=some out) :
    ∀ ρ,(out.map (Level.eval ρ))=ls.map (Level.eval (ρ.withParams s.ps s.values)) := by
  simp [runSubList,source_subst_list] at h
  subst out
  exact sub_list_sound _ _

#print axioms source_mk_sub
#print axioms source_subst
#print axioms source_subst_list
#print axioms source_instantiate
#print axioms make_sub_exact
#print axioms with_nil
#print axioms raw_sub_sound
#print axioms actual_sub_sound
#print axioms sub_list_sound
#print axioms actual_list_sound
end RustConst
