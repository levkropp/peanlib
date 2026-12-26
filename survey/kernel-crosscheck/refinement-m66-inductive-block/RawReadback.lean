import ByteGate
import SortRule
namespace RustTypedReadback
open RustByteGate RustScope RustLevelFlags SleanMetadata KernelLevels RustCheck Lean4Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Preserve every actual semantic payload, including constant names, full
universe lists, natural/string literals, projection names/field indices and
binder labels/options. Metadata closure projection alone omitted these. -/
inductive RawExpr where
  | bvar (i : Nat)
  | sort (l : Level)
  | constant (n : NamePath) (us : List Level)
  | app (f a : RawExpr)
  | lam (n : NamePath) (t b : RawExpr) (bi : CanonicalJson.Binder)
  | pi (n : NamePath) (t b : RawExpr) (bi : CanonicalJson.Binder)
  | letE (n : NamePath) (t v b : RawExpr) (nd : Bool)
  | proj (n : NamePath) (i : Nat) (e : RawExpr)
  | natLit (v : Nat)
  | strLit (bytes : List Nat)
  | mdataEmpty (e : RawExpr)

abbrev RawTable := SparseTable RawExpr

def encodeName : Lean.Name→NamePath
  | .anonymous => []
  | .str pre s => encodeName pre++[.str (s.toUTF8.toList.map UInt8.toNat)]
  | .num pre n => encodeName pre++[.num n]

def decodePart (pre : Lean.Name) : NamePart→Option Lean.Name
  | .num n => some (.num pre n)
  | .str bs => do
    let s ← String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩
    if s.toUTF8.toList.map UInt8.toNat=bs then some (.str pre s) else none

theorem decode_part_exact (pre n : Lean.Name) (part : NamePart) (h : decodePart pre part=some n) :
    encodeName n=encodeName pre++[part] := by
  cases part with
  | num i => cases h; rfl
  | str bs =>
    change ((String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩).bind fun s =>
      if s.toUTF8.toList.map UInt8.toNat=bs then some (.str pre s) else none)=some n at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨s,_,hs⟩ := h
    split at hs
    · rename_i hbytes
      cases hs
      change encodeName pre++[.str (s.toUTF8.toList.map UInt8.toNat)]=encodeName pre++[.str bs]
      rw [hbytes]
    · cases hs

def decodeNameAux (pre : Lean.Name) : NamePath→Option Lean.Name
  | [] => some pre
  | p::ps => do decodeNameAux (← decodePart pre p) ps

def decodeName (ps : NamePath) : Option Lean.Name := decodeNameAux .anonymous ps

theorem decode_name_aux_exact (pre n : Lean.Name) (ps : NamePath) (h : decodeNameAux pre ps=some n) :
    encodeName n=encodeName pre++ps := by
  induction ps generalizing pre with
  | nil => cases h;simp
  | cons p ps ih =>
    simp [decodeNameAux,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,ht⟩ := h
    rw [ih next ht,decode_part_exact _ _ _ hn,List.append_assoc]
    rfl

theorem decode_name_exact (ps : NamePath) (n : Lean.Name) (h : decodeName ps=some n) :
    encodeName n=ps := by
  simpa [encodeName] using decode_name_aux_exact .anonymous n ps h

theorem decode_name_injective (a b : NamePath) (n : Lean.Name)
    (ha : decodeName a=some n) (hb : decodeName b=some n) : a=b :=
  (decode_name_exact a n ha).symm.trans (decode_name_exact b n hb)

def readPrior (st : RawTable) (id child : Nat) : Option RawExpr :=
  if child<id then TableLookup st child else none

def readUniverseArgs (ls : SparseTable LevelRow) (ids : List Nat) : Option (List Level) := do
  pure ((← resolveList ls ids).map LevelRow.tree)

def exprEntry (names : NameTable) (levels : SparseTable LevelRow) (st : RawTable) : WRow→Option (Option (Nat×RawExpr))
  | .bvar id i => some (some (id,.bvar i))
  | .sort id l => do pure (some (id,.sort (← TableLookup levels l).tree))
  | .constant id n us => do pure (some (id,.constant (← TableLookup names n) (← readUniverseArgs levels us)))
  | .app id f a => do pure (some (id,.app (← readPrior st id f) (← readPrior st id a)))
  | .lam id n t b bi => do pure (some (id,.lam (← TableLookup names n) (← readPrior st id t) (← readPrior st id b) bi))
  | .pi id n t b bi => do pure (some (id,.pi (← TableLookup names n) (← readPrior st id t) (← readPrior st id b) bi))
  | .letE id n t v b nd => do pure (some (id,.letE (← TableLookup names n) (← readPrior st id t) (← readPrior st id v) (← readPrior st id b) nd))
  | .proj id n i e => do pure (some (id,.proj (← TableLookup names n) i (← readPrior st id e)))
  | .natVal id v => some (some (id,.natLit v))
  | .strVal id bytes => some (some (id,.strLit bytes))
  | .mdataEmpty id e => do pure (some (id,.mdataEmpty (← readPrior st id e)))
  | _ => some none

def exprStep (names : NameTable) (levels : SparseTable LevelRow) (st : RawTable) (r : WRow) : Option RawTable := do
  let x ← exprEntry names levels st r
  match x with
  | none => some st
  | some (id,e) => fill st id e

def readRaw (names : NameTable) (levels : SparseTable LevelRow) (st : RawTable) : List WRow→Option RawTable
  | [] => some st
  | r::rs => do readRaw names levels (← exprStep names levels st r) rs

/-- Every old source expression ID is append/fill-only semantic readback. -/
theorem expr_step_live (names : NameTable) (levels : SparseTable LevelRow) (st next : RawTable)
    (r : WRow) (h : exprStep names levels st r=some next) (id : Nat) (e : RawExpr)
    (he : TableLookup st id=some e) : TableLookup next id=some e := by
  unfold exprStep at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,hh⟩ := h
  cases x with
  | none => cases hh; exact he
  | some p => exact fill_live _ _ _ _ hh id e he

theorem read_raw_live (names : NameTable) (levels : SparseTable LevelRow) (st next : RawTable)
    (rs : List WRow) (h : readRaw names levels st rs=some next) (id : Nat) (e : RawExpr)
    (he : TableLookup st id=some e) : TableLookup next id=some e := by
  induction rs generalizing st with
  | nil => simp [readRaw] at h;subst next;exact he
  | cons r rs ih =>
    simp [readRaw,Option.bind_eq_some_iff] at h
    obtain ⟨base,hb,ht⟩ := h
    exact ih base ht (expr_step_live _ _ _ _ _ hb _ _ he)

theorem entry_const_exact (names : NameTable) (levels : SparseTable LevelRow) (st : RawTable)
    (id n : Nat) (us : List Nat) (e : RawExpr) (h : exprEntry names levels st (.constant id n us)=some (some (id,e))) :
    ∃ path vals, TableLookup names n=some path ∧ readUniverseArgs levels us=some vals ∧ e=.constant path vals := by
  simp [exprEntry,Option.bind_eq_some_iff] at h
  obtain ⟨path,hp,vs,hv,he⟩ := h
  cases he
  exact ⟨path,vs,hp,hv,rfl⟩

theorem read_raw_append (names : NameTable) (levels : SparseTable LevelRow)
    (st : RawTable) (a b : List WRow) :
    readRaw names levels st (a++b)=(readRaw names levels st a).bind (fun mid=>readRaw names levels mid b) := by
  induction a generalizing st with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,readRaw]
    cases h : exprStep names levels st r with
    | none => rfl
    | some next => exact ih next

theorem exact_entry_readback (names : NameTable) (levels : SparseTable LevelRow) (init base final : RawTable)
    (pre post : List WRow) (row : WRow) (id : Nat) (e : RawExpr)
    (hb : readRaw names levels init pre=some base)
    (hr : exprEntry names levels base row=some (some (id,e)))
    (hf : readRaw names levels init (pre++row::post)=some final) :
    TableLookup final id=some e := by
  rw [read_raw_append,hb] at hf
  change readRaw names levels base (row::post)=some final at hf
  simp [readRaw,Option.bind_eq_some_iff] at hf
  obtain ⟨mid,hm,hp⟩ := hf
  have hfill : fill base id e=some mid := by simpa [exprStep,hr] using hm
  exact read_raw_live _ _ _ _ _ hp _ _ (fill_lookup_new _ _ _ _ hfill).1

/-- Only six Lean4Lean VExpr constructors admitted here; every other kind
is explicitly rejected, rather than erased into a weaker typing task. -/
def toVExpr (ps : List Nat) : RawExpr→Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => do pure (.sort (← translate ps l))
  | .constant path ls => do pure (.const (← decodeName path) (← ls.mapM (translate ps)))
  | .app f a => do pure (.app (← toVExpr ps f) (← toVExpr ps a))
  | .lam _ t b _ => do pure (.lam (← toVExpr ps t) (← toVExpr ps b))
  | .pi _ t b _ => do pure (.forallE (← toVExpr ps t) (← toVExpr ps b))
  | _ => none

#print axioms decode_part_exact
#print axioms decode_name_aux_exact
#print axioms decode_name_exact
#print axioms decode_name_injective
#print axioms expr_step_live
#print axioms read_raw_live
#print axioms entry_const_exact
#print axioms read_raw_append
#print axioms exact_entry_readback
end RustTypedReadback
