import Continued
namespace RustInst
open RustNorm KernelLevels RustConst RustCheck RustTypedReadback Lean4Lean
set_option maxHeartbeats 8000000

/-- Translation into positional names respects every semantic assignment
agreeing at the exact first named occurrence. No assumption on display-name
ordering or numeric ID identity. -/
theorem translated_eval_agree (ps ns : List Nat) (l : Level) (v : VLevel) (ρ : Values)
    (h : translate ps l=some v)
    (a : ∀ p i,ps.findIdx? (·==p)=some i→ρ.param p=ns.getD i 0) :
    l.eval ρ=v.eval ns := by
  induction l generalizing v with
  | zero => simp [translate] at h;subst v;rfl
  | mvar => cases h
  | param p =>
    simp [translate] at h
    obtain ⟨i,hi,he⟩ := h
    subst v
    exact a p i hi
  | succ l ih =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,ih _ hx]
  | max l r il ir =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,il _ hx,ir _ hy]
  | imax l r il ir =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,Lean.Nat.imax,il _ hx,ir _ hy]

theorem translated_values_length (ps : List Nat) (ls : List Level) (vs : List VLevel)
    (h : ls.mapM (translate ps)=some vs) : vs.length=ls.length := by
  induction ls generalizing vs with
  | nil => simp at h;subst vs;rfl
  | cons l ls ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,rs,hr,he⟩ := h
    subst vs
    simp [ih rs hr]

theorem translated_lookup (ps : List Nat) (ls : List Level) (vs : List VLevel)
    (h : ls.mapM (translate ps)=some vs) (i : Nat) (l : Level) (hl : ls[i]?=some l) :
    ∃ v,vs[i]?=some v ∧ translate ps l=some v := by
  induction ls generalizing vs i with
  | nil => simp at hl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,rs,hr,he⟩ := h
    subst vs
    cases i with
    | zero => simp at hl;subst x;exact ⟨v,rfl,hv⟩
    | succ k => exact ih rs hr k (by simpa using hl)

/-- Native source-level direct param/recursive/memo value-flow makes the
same universe as independent positional VLevel.inst, on any decoded current
universe assignment. Arities are exact, not inferred from a specialization. -/
theorem source_inst_equiv (s : Substitution) (cur : List Nat) (args : List VLevel)
    (l : Level) (old new : VLevel) (v : s.Valid)
    (hargs : s.values.mapM (translate cur)=some args)
    (ho : translate s.ps l=some old) (hn : translate cur (rawSub s l)=some new) :
    new≈old.inst args := by
  apply VLevel.equiv_def.mpr
  intro ns
  rw [← translated_eval cur ns _ _ hn,raw_sub_sound,VLevel.eval_inst]
  apply translated_eval_agree s.ps (args.map (VLevel.eval ns)) l old _ ho
  intro p i hi
  have hlt := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  have he : s.ps.length=s.values.length := v
  have hval : i<s.values.length := by rw [←he];exact hlt
  have hlookup := List.getElem?_eq_getElem hval
  obtain ⟨u,hu,htrans⟩ := translated_lookup _ _ _ hargs i _ hlookup
  simp only [Values.withParams,hi,hlookup,List.getD_eq_getElem?_getD,List.getElem?_map,hu,Option.map_some,Option.getD_some]
  exact translated_eval _ _ _ _ htrans

#print axioms translated_eval_agree
#print axioms translated_values_length
#print axioms translated_lookup
#print axioms source_inst_equiv
end RustInst
