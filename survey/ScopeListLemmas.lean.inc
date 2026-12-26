namespace Peanlib.ScopeListSum
universe u v w z
theorem listInsertIdxDistinctPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (leUnshift:BasicLEUnshift) (l:List α) (x:α) (hx:x∉l) :
    Set.InjOn (fun k=>l.insertIdx k x) {n:Nat | n≤l.length} := by
  intro n hn m hm e
  induction l generalizing n m with
  | nil=>
    have h0:n=0:=Nat.le_antisymm hn (Nat.zero_le _)
    have h1:m=0:=Nat.le_antisymm hm (Nat.zero_le _)
    exact h0.trans h1.symm
  | cons a l ih=>
    have hxa:x≠a:=fun h=>hx ((basicConsMemPA shift unshift zero x a l).mpr (Or.inl h))
    have hxl:x∉l:=fun h=>hx ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr h))
    cases n with
    | zero=>
      cases m with
      | zero=>rfl
      | succ m=>exact False.elim (hxa (List.cons.inj e).1)
    | succ n=>
      cases m with
      | zero=>exact False.elim (hxa (List.cons.inj e).1.symm)
      | succ m=>
        have hn':n≤l.length:=(nLeIff _ _).mp (leUnshift n l.length ((nLeIff _ _).mpr hn))
        have hm':m≤l.length:=(nLeIff _ _).mp (leUnshift m l.length ((nLeIff _ _).mpr hm))
        exact congrArg Nat.succ (ih hxl hn' hm' (List.cons.inj e).2)
theorem listFoldrRangeBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:β→α→α) (g:γ→α→α)
    (hfg:Set.range f⊆Set.range g) (n:Nat) (a:α) :
    ∀ l:List β,l.length<n→∃ r:List γ,l.foldr f a=r.foldr g a := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>exact ⟨[],rfl⟩
    | cons b l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      obtain ⟨c,hc⟩:=hfg (show f b∈Set.range f from ⟨b,rfl⟩)
      obtain ⟨r,hr⟩:=ih l hl
      refine ⟨c::r,?_⟩
      change f b (l.foldr f a)=g c (r.foldr g a)
      exact (congrArg (f b) hr).trans (congrArg (fun fn=>fn (r.foldr g a)) hc.symm)
theorem listFoldrRangePA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:β→α→α) (g:γ→α→α)
    (hfg:Set.range f⊆Set.range g) (a:α) : Set.range (List.foldr f a)⊆Set.range (List.foldr g a) := by
  intro v hv
  obtain ⟨l,e⟩:=hv
  obtain ⟨r,hr⟩:=listFoldrRangeBoundPA unshift f g hfg (l.length+1) a l (Nat.lt_succ_self _)
  exact ⟨r,hr.symm.trans e⟩
theorem listFoldlRangeBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→β→α) (g:α→γ→α)
    (hfg:Set.range (fun b a=>f a b)⊆Set.range (fun c a=>g a c)) (n:Nat) :
    ∀ (l:List β) (a:α),l.length<n→∃ r:List γ,l.foldl f a=r.foldl g a := by
  induction n with
  | zero=>intro l a h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l a h
    cases l with
    | nil=>exact ⟨[],rfl⟩
    | cons b l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      obtain ⟨c,hc⟩:=hfg (show (fun a=>f a b)∈Set.range (fun b a=>f a b) from ⟨b,rfl⟩)
      obtain ⟨r,hr⟩:=ih l (f a b) hl
      refine ⟨c::r,?_⟩
      change l.foldl f (f a b)=r.foldl g (g a c)
      exact hr.trans (congrArg (fun t=>List.foldl g t r) (congrArg (fun fn=>fn a) hc.symm))
theorem listFoldlRangePA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→β→α) (g:α→γ→α)
    (hfg:Set.range (fun b a=>f a b)⊆Set.range (fun c a=>g a c)) (a:α) : Set.range (List.foldl f a)⊆Set.range (List.foldl g a) := by
  intro v hv
  obtain ⟨l,e⟩:=hv
  obtain ⟨r,hr⟩:=listFoldlRangeBoundPA unshift f g hfg (l.length+1) l a (Nat.lt_succ_self _)
  exact ⟨r,hr.symm.trans e⟩
theorem listAccumrBoundPA {α:Type u} {β:Type v} {σ:Type w} (unshift:VecUnshift) (f:α→σ→σ×β) (n:Nat) :
    ∀ (l:List α) (s:σ),l.length<n→List.mapAccumr f l s=List.foldr (fun a s=>let r:=f a s.1;(r.1,r.2::s.2)) (s,[]) l := by
  induction n with
  | zero=>intro l s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l s h
    cases l with
    | nil=>rfl
    | cons a l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact congrArg (fun t:σ×List β=>let r:=f a t.1;(r.1,r.2::t.2)) (ih l s hl)
theorem listAccumrPA {α:Type u} {β:Type v} {σ:Type w} (unshift:VecUnshift) (f:α→σ→σ×β) (l:List α) (s:σ) :
    List.mapAccumr f l s=List.foldr (fun a s=>let r:=f a s.1;(r.1,r.2::s.2)) (s,[]) l :=
  listAccumrBoundPA unshift f (l.length+1) l s (Nat.lt_succ_self _)
theorem listAccumr₂BoundPA {α:Type u} {β:Type v} {σ:Type w} {φ:Type z} (unshift:VecUnshift) (f:α→β→σ→σ×φ) (n:Nat) :
    ∀ (l:List α) (r:List β) (s:σ),l.length<n→List.mapAccumr₂ f l r s=List.foldr (fun ab s=>let t:=f ab.1 ab.2 s.1;(t.1,t.2::s.2)) (s,[]) (l.zip r) := by
  induction n with
  | zero=>intro l r s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r s h
    cases l with
    | nil=>cases r <;> rfl
    | cons a l=>
      cases r with
      | nil=>rfl
      | cons b r=>
        have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
        simp only [List.mapAccumr₂,ih l r s hl]
        rfl
theorem listAccumr₂PA {α:Type u} {β:Type v} {σ:Type w} {φ:Type z} (unshift:VecUnshift) (f:α→β→σ→σ×φ) (l:List α) (r:List β) (s:σ) :
    List.mapAccumr₂ f l r s=List.foldr (fun ab s=>let t:=f ab.1 ab.2 s.1;(t.1,t.2::s.2)) (s,[]) (l.zip r) :=
  listAccumr₂BoundPA unshift f (l.length+1) l r s (Nat.lt_succ_self _)
end Peanlib.ScopeListSum
