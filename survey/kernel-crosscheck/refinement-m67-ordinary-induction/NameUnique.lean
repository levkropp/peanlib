import Theorems
namespace RustInst
open RustByteGate RustTypedReadback RustScope RustLevelFlags SleanMetadata RustConst Lean4Lean
set_option maxHeartbeats 8000000

def NameUnique (st : NameTable) : Prop :=
  ∀ i j p,TableLookup st i=some p→TableLookup st j=some p→i=j

theorem empty_name_unique (n : Nat) : NameUnique (List.replicate n none) := by
  intro i j p hi hj
  exact False.elim (table_lookup_valid _ (fun _ : NamePath=>False) (empty_table_valid _ n) i p hi)

theorem fill_name_unique (old next : NameTable) (i : Nat) (path : NamePath)
    (v : NameUnique old) (hn : some path∉old) (h : fill old i path=some next) : NameUnique next := by
  intro a b p ha hb
  have hnew := (fill_lookup_new old next i path h).1
  by_cases ia : a=i
  · subst a
    have he := Option.some.inj (hnew.symm.trans ha)
    subst p
    by_cases ib : b=i
    · exact ib.symm
    · rw [fill_lookup_same _ _ _ _ h _ ib] at hb
      exact False.elim (hn (table_lookup_valid old (fun q=>some q∈old) (fun _ h=>h) b path hb))
  · by_cases ib : b=i
    · subst b
      have he := Option.some.inj (hnew.symm.trans hb)
      subst p
      rw [fill_lookup_same _ _ _ _ h _ ia] at ha
      exact False.elim (hn (table_lookup_valid old (fun q=>some q∈old) (fun _ h=>h) a path ha))
    · rw [fill_lookup_same _ _ _ _ h _ ia] at ha
      rw [fill_lookup_same _ _ _ _ h _ ib] at hb
      exact v _ _ _ ha hb

theorem publish_name_unique (old next : NameTable) (id pre : Nat) (part : NamePart)
    (v : NameUnique old) (h : publishName old id pre part=some next) : NameUnique next := by
  unfold publishName at h
  split at h
  · change ((TableLookup old pre).bind fun p =>
      if some (p++[part]) ∈ old then none else fill old id (p++[part]))=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨p,hp,hh⟩ := h
    split at hh
    · cases hh
    · exact fill_name_unique _ _ _ _ v (by assumption) hh
  · cases h

theorem name_step_unique (old next : NameTable) (r : WRow) (v : NameUnique old)
    (h : nameStep old r=some next) : NameUnique next := by
  cases r <;> simp only [nameStep] at h
  all_goals try (cases h;exact v)
  case nameStr id pre s => exact publish_name_unique _ _ _ _ _ v h
  case nameNum id pre n => exact publish_name_unique _ _ _ _ _ v h

theorem names_replay_unique (old next : NameTable) (rs : List WRow) (v : NameUnique old)
    (h : readNames old rs=some next) : NameUnique next := by
  induction rs generalizing old with
  | nil => simp [readNames] at h;subst next;exact v
  | cons r rs ih =>
    simp [readNames,Option.bind_eq_some_iff] at h
    obtain ⟨middle,hm,ht⟩ := h
    exact ih middle (name_step_unique _ _ _ v hm) ht

theorem name_table_unique (n : Nat) (rows : List WRow) (out : NameTable)
    (h : nameTable n rows=some out) : NameUnique out := by
  unfold nameTable at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨st,hs,ht⟩ := h
  have fresh : some ([]:NamePath)∉List.replicate n none := by
    intro h; have e := List.eq_of_mem_replicate h; cases e
  exact names_replay_unique _ _ _ (fill_name_unique _ _ _ _ (empty_name_unique _) fresh hs) ht

theorem decoded_name_unique (n : Nat) (rows : List WRow) (names : NameTable) (a b : Nat)
    (x y : NamePath) (name : Lean.Name)
    (hn : nameTable n rows=some names) (ha : TableLookup names a=some x) (hb : TableLookup names b=some y)
    (hx : decodeName x=some name) (hy : decodeName y=some name) : a=b := by
  have he := decode_name_injective x y name hx hy
  subst y
  exact name_table_unique _ _ _ hn a b x ha hb

def originalTheoremCandidate (c : Nat) : WRow→Option Target
  | .thm n t p ps all => if n=c then some ⟨n,t,p,ps,all⟩ else none
  | _ => none

def originalTheoremAt (rows : List WRow) (c : Nat) : Option Target :=
  match rows.filterMap (originalTheoremCandidate c) with
  | [t] => some t
  | _ => none

def declaredAt (rows : List WRow) (c : Nat) : Option Decl := do
  let t ← originalTheoremAt rows c
  some ⟨.thm,t.levelParams,t.typeId⟩

theorem theorem_at_exact (rows : List WRow) (c ty pf : Nat) (ps all : List Nat) (target : Target)
    (hm : CanonicalJson.Row.thm c ty pf ps all∈rows) (h : originalTheoremAt rows c=some target) :
    target=⟨c,ty,pf,ps,all⟩ := by
  unfold originalTheoremAt at h
  split at h
  · rename_i out he
    cases h
    have hs : (⟨c,ty,pf,ps,all⟩ : Target)∈rows.filterMap (originalTheoremCandidate c) := by
      apply List.mem_filterMap.mpr
      exact ⟨.thm c ty pf ps all,hm,by simp [originalTheoremCandidate]⟩
    rw [he] at hs
    have eq : (⟨c,ty,pf,ps,all⟩ : Target)=target := by simpa using hs
    exact eq.symm
  · cases h

/-- Exact decoded NameId in a verified theorem-only source environment selects
the one actual original declaration, with exact type ID, original universe
names and checked translated type. No arbitrary numerical name alias or
unvalidated source signature is admitted. -/
theorem verified_const_signature (rows : List WRow) (env : VEnv) (ci : VConstant)
    (c : Nat) (d : Decl) (name : Lean.Name) (names : NameTable) (path : NamePath)
    (verified : Verified rows env) (hc : env.constants name=some ci)
    (hn : nameTable (rows.length+1) rows=some names) (hp : TableLookup names c=some path)
    (hd : decodeName path=some name) (h : declaredAt rows c=some d) :
    ∃ earlier ty pf ps out, Verified rows earlier ∧
      CanonicalJson.Row.thm c ty pf ps [c]∈rows ∧
      d=⟨.thm,ps,ty⟩ ∧ readTarget rows ⟨c,ty,pf,ps,[c]⟩=some out ∧
      ci=⟨ps.length,out.type⟩ ∧ earlier.HasType ps.length [] out.type (.sort .zero) ∧
      earlier.HasType ps.length [] out.value out.type := by
  obtain ⟨earlier,n,ty,pf,ps,table,path',out,hv,hr,ht,hp',hd',hrd,hci,hty,hval⟩ :=
    verified_const_origin _ _ _ _ verified hc
  have he := Option.some.inj (ht.symm.trans hn)
  subst table
  have idEq := decoded_name_unique _ _ _ c n path path' name hn hp hp' hd hd'
  subst n
  unfold declaredAt at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨target,htarget,hde⟩ := h
  have htargetEq := theorem_at_exact _ _ _ _ _ _ _ hr htarget
  subst target
  subst d
  exact ⟨earlier,ty,pf,ps,out,hv,hr,rfl,hrd,hci,hty,hval⟩

#print axioms empty_name_unique
#print axioms fill_name_unique
#print axioms publish_name_unique
#print axioms name_step_unique
#print axioms names_replay_unique
#print axioms name_table_unique
#print axioms decoded_name_unique
#print axioms theorem_at_exact
#print axioms verified_const_signature
end RustInst
