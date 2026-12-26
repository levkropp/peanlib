import Support
namespace SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- A projection of each native expression row's child IDs and metadata-bearing data.
Level flags are read from the separately bound level tables. Cold payloads/other
identity fields are not modeled by this metadata projection. -/
inductive Raw (C : Type) where
  | bvar (i : Nat)
  | fvar (own : Bool)
  | mvar
  | sort (flags : Nat)
  | const (flags : Nat)
  | app (f a : C)
  | lam (type body : C)
  | pi (type body : C)
  | letE (type value body : C)
  | natLit
  | strLit
  | mdata (e : C)
  | proj (e : C)

def Raw.mapM {C D : Type} (f : C→Option D) : Raw C → Option (Raw D)
  | .bvar i => some (.bvar i)
  | .fvar own => some (.fvar own)
  | .mvar => some .mvar
  | .sort flags => some (.sort flags)
  | .const flags => some (.const flags)
  | .app a b => do pure (.app (← f a) (← f b))
  | .lam a b => do pure (.lam (← f a) (← f b))
  | .pi a b => do pure (.pi (← f a) (← f b))
  | .letE a b c => do pure (.letE (← f a) (← f b) (← f c))
  | .natLit => some .natLit
  | .strLit => some .strLit
  | .mdata a => do pure (.mdata (← f a))
  | .proj a => do pure (.proj (← f a))

def Raw.all {C : Type} (p : C→Prop) : Raw C→Prop
  | .app a b | .lam a b | .pi a b => p a ∧ p b
  | .letE a b c => p a ∧ p b ∧ p c
  | .mdata a | .proj a => p a
  | _ => True

structure Row where
  tree : E
  packed : Packed

def Row.Valid (r : Row) : Prop := r.packed = build r.tree

/-- Local builder exactly uses looked-up child metadata, not a recursive
recomputation over the whole independent expression tree. -/
def Raw.assemble : Raw Row→Row
  | .bvar i => ⟨.bvar i, nativeMake false false 0 (min (i+1) wordMax) (if i<31 then 1 <<< i else wordMax)⟩
  | .fvar own => ⟨.fvar own, nativeMake false false (1 ||| if own then 32 else 0) 0 0⟩
  | .mvar => ⟨.mvar,nativeMake false false 2 0 0⟩
  | .sort f => ⟨.sort f,nativeMake false false (levelExprFlags f) 0 0⟩
  | .const f => ⟨.const f,nativeMake false false (levelExprFlags f) 0 0⟩
  | .app a b => ⟨.app a.tree b.tree,nativeMake false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (nativeWider a.packed b.packed)
    (nativeSupportForParent a.packed ||| nativeSupportForParent b.packed)⟩
  | .lam a b => ⟨.lam a.tree b.tree,nativeMake false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (max (nativeRange a.packed) (nativeUnder (nativeRange b.packed)))
    (nativeSupportForParent a.packed ||| nativeSupportUnder (nativeSupportForParent b.packed))⟩
  | .pi a b => ⟨.pi a.tree b.tree,nativeMake false false
    (nativeFlags a.packed ||| nativeFlags b.packed) (max (nativeRange a.packed) (nativeUnder (nativeRange b.packed)))
    (nativeSupportForParent a.packed ||| nativeSupportUnder (nativeSupportForParent b.packed))⟩
  | .letE a b c => ⟨.letE a.tree b.tree c.tree,nativeMake true false
    (nativeFlags a.packed ||| nativeFlags b.packed ||| nativeFlags c.packed)
    (max (nativeWider a.packed b.packed) (nativeUnder (nativeRange c.packed))) 0⟩
  | .natLit => ⟨.natLit,nativeMake false false 0 0 0⟩
  | .strLit => ⟨.strLit,nativeMake false false 0 0 0⟩
  | .mdata a => ⟨.mdata a.tree,nativeMake false false (nativeFlags a.packed) (nativeRange a.packed) (nativeSupportForParent a.packed)⟩
  | .proj a => ⟨.proj a.tree,nativeMake false false (nativeFlags a.packed) (nativeRange a.packed) (nativeSupportForParent a.packed)⟩

theorem assemble_valid (r : Raw Row) (h : r.all Row.Valid) : r.assemble.Valid := by
  cases r <;> simp [Raw.all,Raw.assemble,Row.Valid,build] at h ⊢
  all_goals try simp [h]
  all_goals rcases h with ⟨h1,h2⟩
  all_goals try simp [h1,h2]

abbrev Arena := List Row
def Arena.Valid (st : Arena) : Prop := ∀ r : Row, r ∈ st → r.Valid

theorem lookup_valid (st : Arena) (h : Arena.Valid st) (i : Nat) (r : Row) (he : st[i]?=some r) : r.Valid :=
  h _ (List.mem_of_getElem? he)

theorem mapM_valid {C D : Type} (raw : Raw C) (f : C→Option D) (p : D→Prop)
    (hf : ∀ i r, f i=some r → p r) (d : Raw D) (hr : raw.mapM f=some d) :
    d.all p := by
  cases raw <;> simp [Raw.mapM,Option.bind_eq_some_iff] at hr
  all_goals try (subst d; trivial)
  all_goals try (
    rcases hr with ⟨a,ha,b,hb,hd⟩
    subst d
    exact ⟨hf _ _ ha,hf _ _ hb⟩)
  all_goals try (
    rcases hr with ⟨a,ha,b,hb,c,hc,hd⟩
    subst d
    exact ⟨hf _ _ ha,hf _ _ hb,hf _ _ hc⟩)
  all_goals rcases hr with ⟨a,ha,hd⟩ <;> subst d <;> exact hf _ _ ha

/-- Bottom-up dense publication with checked earlier references. Invalid ID
(including a hole in the actual source) has no successful result. This
represents the single-worker append-only logical state transition, not native
allocation/scheduling. -/
def publish (st : Arena) (raw : Raw Nat) : Option Arena := do
  let resolved ← raw.mapM (fun i => st[i]?)
  pure (st ++ [resolved.assemble])

theorem publish_preserves (st next : Arena) (raw : Raw Nat) (inv : Arena.Valid st)
    (h : publish st raw=some next) : Arena.Valid next := by
  unfold publish at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,hn⟩ := h
  subst next
  have allValid := mapM_valid raw (fun i => st[i]?) Row.Valid (lookup_valid st inv) r hr
  have hnew := assemble_valid r allValid
  intro x hx
  simp at hx
  rcases hx with h|h
  · exact inv _ h
  · subst x; exact hnew

def replay (st : Arena) : List (Raw Nat)→Option Arena
  | [] => some st
  | raw::rest => do replay (← publish st raw) rest

theorem replay_preserves (initial : Arena) (raws : List (Raw Nat)) (final : Arena)
    (inv : Arena.Valid initial) (h : replay initial raws=some final) : Arena.Valid final := by
  induction raws generalizing initial with
  | nil => simp [replay] at h; subst final; exact inv
  | cons raw raws ih =>
    simp [replay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,hr⟩ := h
    exact ih next (publish_preserves initial next raw inv hn) hr

theorem empty_valid : Arena.Valid ([] : Arena) := by intro x hx; cases hx

theorem replay_established (raws : List (Raw Nat)) (final : Arena)
    (h : replay [] raws=some final) : Arena.Valid final :=
  replay_preserves [] raws final empty_valid h

theorem replay_all_closed (raws : List (Raw Nat)) (final : Arena) (h : replay [] raws = some final)
    (i : Nat) (r : Row) (hr : final[i]?=some r) (hc : checkerClosed r.packed) :
    ScopedAt r.tree 0 ∧ contains r.tree .fvar=false ∧ contains r.tree .exprMVar=false ∧ contains r.tree .levelMVar=false := by
  have hv := lookup_valid final (replay_established raws final h) i r hr
  unfold Row.Valid at hv
  rw [hv] at hc
  exact check_closed_sound r.tree hc

theorem replay_all_support (raws : List (Raw Nat)) (final : Arena) (h : replay [] raws = some final)
    (i : Nat) (r : Row) (hr : final[i]?=some r) (s : Nat) (hs : nativeSupportMask r.packed=some s) :
    ExactMask r.tree s := by
  have hv := lookup_valid final (replay_established raws final h) i r hr
  unfold Row.Valid at hv
  rw [hv] at hs
  exact support_mask_exact r.tree s hs

#print axioms mapM_valid
#print axioms assemble_valid
#print axioms publish_preserves
#print axioms replay_established
#print axioms replay_all_closed
#print axioms replay_all_support
end SleanMetadata
