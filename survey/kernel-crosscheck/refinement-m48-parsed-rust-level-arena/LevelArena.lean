import ParsedRust
namespace RustLevel
open KernelLevels
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

inductive RawLevel where
  | zero
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (name : Nat)
  | mvar (name : Nat)
deriving DecidableEq, Repr

structure Entry where
  raw : RawLevel
  tree : Level
deriving DecidableEq, Repr

abbrev Arena := List Entry
def treeAt (st : Arena) (id : Nat) : Option Level :=
  st[id]?.map Entry.tree

/-- Checked native-style LevelNode construction: payload references must be
already published. An absent/hole ID has no successful read. -/
def buildTree (st : Arena) : RawLevel→Option Level
  | .zero => some .zero
  | .succ a => do pure (.succ (← treeAt st a))
  | .max a b => do pure (.max (← treeAt st a) (← treeAt st b))
  | .imax a b => do pure (.imax (← treeAt st a) (← treeAt st b))
  | .param n => some (.param n)
  | .mvar n => some (.mvar n)

def ValidArena (st : Arena) : Prop := ∀ r∈st, buildTree st r.raw=some r.tree

def publish (st : Arena) (raw : RawLevel) : Option Arena := do
  let tree ← buildTree st raw
  pure (st++[⟨raw,tree⟩])

theorem lookup_extend (st tail : Arena) (i : Nat) (e : Entry) (h : st[i]?=some e) :
    (st++tail)[i]?=some e := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hi]
  exact h

theorem treeAt_extend (st tail : Arena) (i : Nat) (l : Level) (h : treeAt st i=some l) :
    treeAt (st++tail) i=some l := by
  unfold treeAt at *
  cases he : st[i]? with
  | none => simp [he] at h
  | some e =>
    rw [lookup_extend st tail i e he]
    simpa [he] using h

theorem build_extend (st tail : Arena) (raw : RawLevel) (l : Level) (h : buildTree st raw=some l) :
    buildTree (st++tail) raw=some l := by
  cases raw <;> simp [buildTree,Option.bind_eq_some_iff] at h ⊢
  all_goals try exact h
  case succ a =>
    obtain ⟨x,hx,hl⟩ := h
    exact ⟨x,treeAt_extend st tail a x hx,hl⟩
  case max a b =>
    obtain ⟨x,hx,y,hy,hl⟩ := h
    exact ⟨x,treeAt_extend st tail a x hx,y,treeAt_extend st tail b y hy,hl⟩
  case imax a b =>
    obtain ⟨x,hx,y,hy,hl⟩ := h
    exact ⟨x,treeAt_extend st tail a x hx,y,treeAt_extend st tail b y hy,hl⟩

theorem publish_preserves (st next : Arena) (raw : RawLevel) (inv : ValidArena st)
    (h : publish st raw=some next) : ValidArena next := by
  unfold publish at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨tree,ht,hn⟩ := h
  subst next
  intro r hr
  simp at hr
  rcases hr with hr|hr
  · exact build_extend st _ _ _ (inv _ hr)
  · subst r
    exact build_extend st _ _ _ ht

def replay (st : Arena) : List RawLevel→Option Arena
  | [] => some st
  | raw::rest => do replay (← publish st raw) rest

theorem replay_preserves (st final : Arena) (raws : List RawLevel) (inv : ValidArena st)
    (h : replay st raws=some final) : ValidArena final := by
  induction raws generalizing st with
  | nil => simp [replay] at h; subst final; exact inv
  | cons raw rest ih =>
    simp [replay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,hr⟩ := h
    exact ih next (publish_preserves st next raw inv hn) hr

theorem replay_established (raws : List RawLevel) (final : Arena) (h : replay [] raws=some final) :
    ValidArena final :=
  replay_preserves [] final raws (by intro r hr; cases hr) h

inductive IdPayload where | level (id : Nat) | name (id : Nat)
deriving DecidableEq, Repr

def rawView : RawLevel→Tag×List IdPayload
  | .zero => (.zero,[])
  | .succ a => (.succ,[.level a])
  | .max a b => (.max,[.level a,.level b])
  | .imax a b => (.imax,[.level a,.level b])
  | .param n => (.param,[.name n])
  | .mvar n => (.mvar,[.name n])

abbrev IdBindings := List (Var×IdPayload)
def idBindPat (p : Pat) (r : RawLevel) : Option IdBindings :=
  let (tag,fields) := rawView r
  if p.tag=tag ∧ p.vars.length=fields.length then
    some ((p.vars.zip fields).filter (fun x => decide (x.1≠.wild)))
  else none

def idMatchPatterns : List Pat→RawLevel→Option IdBindings
  | [],_ => none
  | p::ps,r => match idBindPat p r with
    | some bs => some bs
    | none => idMatchPatterns ps r

def idFindArm : List Arm→RawLevel→Option (Ast×IdBindings)
  | [],_ => none
  | a::rest,r => match idMatchPatterns a.patterns r with
    | some bs => some (a.rhs,bs)
    | none => idFindArm rest r

def idLookup (bs : IdBindings) (v : Var) : Option IdPayload :=
  (bs.find? (fun x => decide (x.1=v))).map Prod.snd

/-- Same formal parsed Rust AST control semantics, this time recursively
reading native-style ID rows instead of a recursively supplied tree. -/
def executeRaw (p : Proc) (recurse : Nat→Option Bool) (raw : RawLevel) : Option Bool := do
  let (ast,bs) ← idFindArm p.arms raw
  evalAst (fun f v => do
    if f=p.name then
      let some (.level child) := idLookup bs v | none
      recurse child
    else none) ast

def executeIds (p : Proc) (st : Arena) : Nat→Nat→Option Bool
  | 0,_ => none
  | fuel+1,id => do
    let row ← st[id]?
    executeRaw p (executeIds p st fuel) row.raw

theorem execute_lookup (p : Proc) (st : Arena) (id fuel : Nat) (e : Entry)
    (h : st[id]?=some e) :
    executeIds p st (fuel+1) id=executeRaw p (executeIds p st fuel) e.raw := by
  simp only [executeIds,h]
  rfl

theorem normal_id_max (st : Arena) (id fuel a b : Nat) (e : Entry)
    (h : st[id]?=some e) (hr : e.raw=.max a b) :
    executeIds normalProg st (fuel+1) id=(do if (← executeIds normalProg st fuel a) then executeIds normalProg st fuel b else some false) := by
  rw [execute_lookup _ _ _ _ _ h,hr]
  rfl

theorem normal_id_imax (st : Arena) (id fuel a b : Nat) (e : Entry)
    (h : st[id]?=some e) (hr : e.raw=.imax a b) :
    executeIds normalProg st (fuel+1) id=executeIds normalProg st fuel b := by
  rw [execute_lookup _ _ _ _ _ h,hr]
  rfl

theorem nonzero_id_max (st : Arena) (id fuel a b : Nat) (e : Entry)
    (h : st[id]?=some e) (hr : e.raw=.max a b) :
    executeIds nonzeroProg st (fuel+1) id=(do if (← executeIds nonzeroProg st fuel a) then some true else executeIds nonzeroProg st fuel b) := by
  rw [execute_lookup _ _ _ _ _ h,hr]
  rfl

theorem nonzero_id_imax (st : Arena) (id fuel a b : Nat) (e : Entry)
    (h : st[id]?=some e) (hr : e.raw=.imax a b) :
    executeIds nonzeroProg st (fuel+1) id=executeIds nonzeroProg st fuel b := by
  rw [execute_lookup _ _ _ _ _ h,hr]
  rfl

theorem treeAt_entry (st : Arena) (i : Nat) (l : Level) (h : treeAt st i=some l) :
    ∃ e, st[i]?=some e ∧ e.tree=l := by
  unfold treeAt at h
  cases he : st[i]? with
  | none => simp [he] at h
  | some e =>
    simp [he] at h
    exact ⟨e,rfl,h⟩

theorem normal_ids_sound (st : Arena) (inv : ValidArena st) (fuel id : Nat)
    (e : Entry) (he : st[id]?=some e) (b : Bool) (h : executeIds normalProg st fuel id=some b) :
    normalizesToZero e.tree=b := by
  induction fuel generalizing id e b with
  | zero => simp [executeIds] at h
  | succ fuel ih =>
    have hv := inv e (List.mem_of_getElem? he)
    cases hr : e.raw
    all_goals simp [buildTree,hr,Option.bind_eq_some_iff] at hv
    all_goals try (
      rw [← hv]
      rw [execute_lookup _ _ _ _ _ he,hr] at h
      exact Option.some.inj h)
    case succ a =>
      obtain ⟨x,hx,ht⟩ := hv
      rw [← ht]
      rw [execute_lookup _ _ _ _ _ he,hr] at h
      exact Option.some.inj h
    case max a c =>
      obtain ⟨x,hx,y,hy,ht⟩ := hv
      obtain ⟨ea,hea,hta⟩ := treeAt_entry st a x hx
      obtain ⟨ec,hec,htc⟩ := treeAt_entry st c y hy
      rw [normal_id_max st id fuel a c e he hr] at h
      rw [← ht,normalizesToZero,← hta,← htc]
      cases ha : executeIds normalProg st fuel a with
      | none => simp [ha] at h
      | some z =>
        have hz := ih a ea hea z ha
        cases z
        · simp [ha] at h; simp [hz,h]
        · simp [ha] at h; simp [hz,ih c ec hec b h]
    case imax a c =>
      obtain ⟨x,hx,y,hy,ht⟩ := hv
      obtain ⟨ec,hec,htc⟩ := treeAt_entry st c y hy
      rw [normal_id_imax st id fuel a c e he hr] at h
      rw [← ht,normalizesToZero,← htc]
      exact ih c ec hec b h

theorem nonzero_ids_sound (st : Arena) (inv : ValidArena st) (fuel id : Nat)
    (e : Entry) (he : st[id]?=some e) (b : Bool) (h : executeIds nonzeroProg st fuel id=some b) :
    isNotZero e.tree=b := by
  induction fuel generalizing id e b with
  | zero => simp [executeIds] at h
  | succ fuel ih =>
    have hv := inv e (List.mem_of_getElem? he)
    cases hr : e.raw
    all_goals simp [buildTree,hr,Option.bind_eq_some_iff] at hv
    all_goals try (
      rw [← hv]
      rw [execute_lookup _ _ _ _ _ he,hr] at h
      exact Option.some.inj h)
    case succ a =>
      obtain ⟨x,hx,ht⟩ := hv
      rw [← ht]
      rw [execute_lookup _ _ _ _ _ he,hr] at h
      exact Option.some.inj h
    case max a c =>
      obtain ⟨x,hx,y,hy,ht⟩ := hv
      obtain ⟨ea,hea,hta⟩ := treeAt_entry st a x hx
      obtain ⟨ec,hec,htc⟩ := treeAt_entry st c y hy
      rw [nonzero_id_max st id fuel a c e he hr] at h
      rw [← ht,isNotZero,← hta,← htc]
      cases ha : executeIds nonzeroProg st fuel a with
      | none => simp [ha] at h
      | some z =>
        have hz := ih a ea hea z ha
        cases z
        · simp [ha] at h; simp [hz,ih c ec hec b h]
        · simp [ha] at h; simp [hz,h]
    case imax a c =>
      obtain ⟨x,hx,y,hy,ht⟩ := hv
      obtain ⟨ec,hec,htc⟩ := treeAt_entry st c y hy
      rw [nonzero_id_imax st id fuel a c e he hr] at h
      rw [← ht,isNotZero,← htc]
      exact ih c ec hec b h

def executeSourceIds (src : List Nat) (st : Arena) (fuel id : Nat) : Option Bool := do
  executeIds (← parseProc src) st fuel id

/-- The exact parsed tagged bytes interpreted through arbitrary checked
publication replay, no externally assumed per-row tree/readback invariant. -/
theorem replayed_source_normal_zero (raws : List RawLevel) (st : Arena) (hs : replay [] raws=some st)
    (fuel id : Nat) (e : Entry) (he : st[id]?=some e)
    (h : executeSourceIds ExactSource.normalizesToZeroRust st fuel id=some true) (ρ : Values) :
    e.tree.eval ρ=0 := by
  have h' : executeIds normalProg st fuel id=some true := by
    simpa [executeSourceIds,actual_normal_parse] using h
  exact normalizesToZero_right ρ (normal_ids_sound st (replay_established raws st hs) fuel id e he true h')

theorem replayed_source_nonzero_positive (raws : List RawLevel) (st : Arena) (hs : replay [] raws=some st)
    (fuel id : Nat) (e : Entry) (he : st[id]?=some e)
    (h : executeSourceIds ExactSource.isNotZeroRust st fuel id=some true) (ρ : Values) :
    0<e.tree.eval ρ := by
  have h' : executeIds nonzeroProg st fuel id=some true := by
    simpa [executeSourceIds,actual_nonzero_parse] using h
  exact isNotZero_right ρ (nonzero_ids_sound st (replay_established raws st hs) fuel id e he true h')

#print axioms publish_preserves
#print axioms replay_established
#print axioms normal_ids_sound
#print axioms nonzero_ids_sound
#print axioms replayed_source_normal_zero
#print axioms replayed_source_nonzero_positive
end RustLevel
