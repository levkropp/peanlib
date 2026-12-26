import BoundTyped
namespace RustTypedReadback
open RustByteGate RustLevelFlags SleanMetadata Lean4Lean RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Only singleton theorem declarations can enter this restricted environment.
Axioms, definitions, opaque, inductive groups and quotients fail closed.
Every declaration is independently checked against prior admitted theorems. -/
def addTheoremRow (rows : List WRow) (env : VEnv) : WRow→Option VEnv
  | .thm n t v ps all => do
    if all≠[n] then none else
    let names ← nameTable (rows.length+1) rows
    let path ← TableLookup names n
    let name ← decodeName path
    let out ← readTarget rows ⟨n,t,v,ps,all⟩
    if checkTheorem env ps.length out.type out.value then env.addConst name ⟨ps.length,out.type⟩ else none
  | .axiomR .. | .defn .. | .opaqueR .. | .quot .. | .inductiveR .. => none
  | _ => some env

/-- A full proof history. Environment type readbacks are bound to actual
published original theorem rows, no arbitrary signature trust. -/
inductive Verified (rows : List WRow) : VEnv→Prop where
  | empty : Verified rows VEnv.empty
  | next {env next : VEnv} (prior : Verified rows env) (n t v : Nat) (ps : List Nat)
      (source : CanonicalJson.Row.thm n t v ps [n]∈rows)
      (names : NameTable) (path : NamePath) (name : Lean.Name)
      (hnames : nameTable (rows.length+1) rows=some names) (hpath : TableLookup names n=some path)
      (hname : decodeName path=some name) (out : TypedTarget)
      (hread : readTarget rows ⟨n,t,v,ps,[n]⟩=some out)
      (ht : env.HasType ps.length [] out.type (.sort .zero))
      (hv : env.HasType ps.length [] out.value out.type)
      (ha : env.addConst name ⟨ps.length,out.type⟩=some next) :
      Verified rows next

theorem step_verified (rows : List WRow) (env next : VEnv) (row : WRow)
    (hr : row∈rows) (v : Verified rows env) (h : addTheoremRow rows env row=some next) :
    Verified rows next := by
  cases row <;> simp only [addTheoremRow] at h
  all_goals try (cases h; exact v)
  case thm n t value ps all =>
    split at h
    · cases h
    · rename_i ha
      have he : all=[n] := Classical.not_not.mp ha
      subst all
      change ((nameTable (rows.length+1) rows).bind fun names =>
        (TableLookup names n).bind fun path =>
        (decodeName path).bind fun name =>
        (readTarget rows ⟨n,t,value,ps,[n]⟩).bind fun out =>
        if checkTheorem env ps.length out.type out.value then env.addConst name ⟨ps.length,out.type⟩ else none)=some next at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨names,hn,path,hp,name,hd,out,ho,hh⟩ := h
      split at hh
      · rename_i hc
        have hs := checkTheorem_sound hc
        exact .next v n t value ps hr names path name hn hp hd out ho hs.1 hs.2 hh
      · cases hh
  all_goals contradiction

def replayTheorems (rows : List WRow) (env : VEnv) : List WRow→Option VEnv
  | [] => some env
  | r::rs => do replayTheorems rows (← addTheoremRow rows env r) rs

theorem replay_verified (rows ls : List WRow) (env next : VEnv)
    (v : Verified rows env) (hr : ∀ r∈ls,r∈rows) (h : replayTheorems rows env ls=some next) :
    Verified rows next := by
  induction ls generalizing env with
  | nil => simp [replayTheorems] at h;subst next;exact v
  | cons row ls ih =>
    simp [replayTheorems,Option.bind_eq_some_iff] at h
    obtain ⟨middle,hm,ht⟩ := h
    exact ih middle (step_verified _ _ _ _ (hr row (by simp)) v hm) (fun r h=>hr r (by simp [h])) ht

def theoremBundleGate (expected : List Nat) (rows : List WRow) : Option VEnv :=
  if encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true
  then replayTheorems rows VEnv.empty rows else none

theorem theorem_bundle_sound (expected : List Nat) (rows : List WRow) (out : VEnv)
    (h : theoremBundleGate expected rows=some out) :
    encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true ∧ Verified rows out := by
  unfold theoremBundleGate at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2.1,he.2.2,replay_verified rows rows _ _ .empty (fun _ h=>h) h⟩
  · cases h

theorem add_const_unchanged_defeq (env next : VEnv) (name : Lean.Name) (ci : VConstant)
    (h : env.addConst name ci=some next) : next.defeqs=env.defeqs := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · cases h;rfl

theorem verified_defeq_empty (rows : List WRow) (env : VEnv) (h : Verified rows env) :
    env.defeqs=fun _=>False := by
  induction h
  case empty => rfl
  case next ha ih => exact (add_const_unchanged_defeq _ _ _ _ ha).trans ih

theorem add_const_lookup {env next : VEnv} {name : Lean.Name} {ci : VConstant}
    (h : env.addConst name ci=some next) (n' : Lean.Name) (c' : VConstant)
    (h' : next.constants n'=some c') :
    (n'=name ∧ c'=ci) ∨ env.constants n'=some c' := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · cases h
    change (if name=n' then some ci else env.constants n')=some c' at h'
    split at h'
    · cases h';exact .inl ⟨by symm;assumption,rfl⟩
    · exact .inr h'

/-- Every final constant has an earlier proved theorem with the exact source
row and exact raw/translated type+value readback. No assumption that a supplied
environment signature was legal or contained no hidden axioms. -/
theorem verified_const_origin (rows : List WRow) (env : VEnv) (name : Lean.Name) (ci : VConstant)
    (v : Verified rows env) (h : env.constants name=some ci) :
    ∃ earlier n t proof ps names path out, Verified rows earlier ∧
      CanonicalJson.Row.thm n t proof ps [n]∈rows ∧
      nameTable (rows.length+1) rows=some names ∧ TableLookup names n=some path ∧ decodeName path=some name ∧
      readTarget rows ⟨n,t,proof,ps,[n]⟩=some out ∧ ci=⟨ps.length,out.type⟩ ∧
      earlier.HasType ps.length [] out.type (.sort .zero) ∧ earlier.HasType ps.length [] out.value out.type := by
  induction v with
  | empty => cases h
  | @next env next prior n t proof ps source names path n' hnames hpath hname out hread ht hv ha ih =>
    rcases add_const_lookup ha name ci h with ⟨he,he'⟩|ho
    · subst n'
      subst ci
      exact ⟨env,n,t,proof,ps,names,path,out,prior,source,hnames,hpath,hname,hread,rfl,ht,hv⟩
    · exact ih ho

#print axioms step_verified
#print axioms replay_verified
#print axioms theorem_bundle_sound
#print axioms add_const_unchanged_defeq
#print axioms verified_defeq_empty
#print axioms add_const_lookup
#print axioms verified_const_origin
end RustTypedReadback
