namespace Peanlib.ScopeListSum
universe u v w

theorem sigmaMap1KeysCF {α:Type u} {δ:Type v} {γ:Type w} (f:α→ δ) (l:List (Sigma (fun _:α=>γ))) : (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).keys=l.keys.map f := by
  induction l with | nil=>rfl | cons p l ih=>exact congrArg (List.cons (f p.1)) ih

theorem sigmaMap1NodupPA {α:Type u} {δ:Type v} {γ:Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:α→ δ) (inj:Function.Injective f) (l:List (Sigma (fun _:α=>γ))) (nd:l.NodupKeys) : (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).NodupKeys := by
  change (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).keys.Nodup
  rw [sigmaMap1KeysCF]
  exact nodupMapOnPA s us z f l.keys (fun x _ y _ e=>inj e) nd

theorem sigmaMap2KeysPA {α:Type u} {β:α→ Type v} {γ:α→ Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:(a:α)→ β a→ γ a) (l:List (Sigma β)) : (l.map (Sigma.map id f)).keys=l.keys := by
  let F:Sigma β→ Sigma γ:=Sigma.map id f
  let q:=l.map F
  have el:q.keys.length=l.keys.length := (basicMapLengthCF Sigma.fst q).trans ((basicMapLengthCF F l).trans (basicMapLengthCF Sigma.fst l).symm)
  apply basicExtGetPA s z q.keys l.keys el
  intro i hi hj
  have hq:i<q.length := basicMapLengthCF Sigma.fst q ▸ hi
  have hl:i<l.length := basicMapLengthCF Sigma.fst l ▸ hj
  have h1:=basicMapReadPA us F l i hl hq
  have h2:=basicMapReadPA us Sigma.fst q i hq hi
  have h3:=basicMapReadPA us Sigma.fst l i hl hj
  exact h2.symm.trans ((congrArg Sigma.fst h1).symm.trans h3)

theorem sigmaMap2NodupPA {α:Type u} {β:α→ Type v} {γ:α→ Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:(a:α)→ β a→ γ a) (l:List (Sigma β)) (nd:l.NodupKeys) : (l.map (Sigma.map id f)).NodupKeys := by
  change (l.map (Sigma.map id f)).keys.Nodup
  rw [sigmaMap2KeysPA s us z f l]
  exact nd

theorem sigmaPermMapCF {α:Type u} {β:Type v} (f:α→ β) {l r:List α} (p:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction p with
  | nil=>exact .nil
  | cons a p ih=>exact .cons _ ih
  | swap a b l=>exact .swap _ _ _
  | trans a b ih1 ih2=>exact .trans ih1 ih2

theorem sigmaPermMemPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List α} (p:l.Perm r) {a:α} (h:a∈l) : a∈r := by
  induction p with
  | nil=>exact False.elim (nomatch h)
  | cons b p ih=>cases (basicConsMemPA s us z a b _).mp h with | inl e=>exact (basicConsMemPA s us z a b _).mpr (Or.inl e) | inr h=>exact (basicConsMemPA s us z a b _).mpr (Or.inr (ih h))
  | swap b c l=>
    cases (basicConsMemPA s us z a c (b::l)).mp h with
    | inl e=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inr ((basicConsMemPA s us z a c l).mpr (Or.inl e)))
    | inr h=>cases (basicConsMemPA s us z a b l).mp h with
      | inl e=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inl e)
      | inr h=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inr ((basicConsMemPA s us z a c l).mpr (Or.inr h)))
  | trans p q ih1 ih2=>exact ih2 (ih1 h)

theorem sigmaPermNodupListPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List α} (p:l.Perm r) (nd:l.Nodup) : r.Nodup := by
  induction p with
  | nil=>exact nd
  | cons a p ih=>
    obtain ⟨no,nt⟩:=(nodupConsPA s us z a _).mp nd
    exact (nodupConsPA s us z a _).mpr ⟨fun hm=>no (sigmaPermMemPA s us z p.symm hm),ih nt⟩
  | swap a b l=>
    obtain ⟨nb,nt⟩:=(nodupConsPA s us z b (a::l)).mp nd
    obtain ⟨na,nl⟩:=(nodupConsPA s us z a l).mp nt
    refine (nodupConsPA s us z a (b::l)).mpr ⟨?_,(nodupConsPA s us z b l).mpr ⟨fun h=>nb (.tail _ h),nl⟩⟩
    intro h
    cases (basicConsMemPA s us z a b l).mp h with
    | inl e=>exact nb (e ▸ List.Mem.head l)
    | inr h=>exact na h
  | trans p q ih1 ih2=>exact ih2 (ih1 nd)

theorem sigmaPermKeysPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (p:l.Perm r) : l.NodupKeys ↔ r.NodupKeys := by
  have q:=sigmaPermMapCF Sigma.fst p
  exact ⟨sigmaPermNodupListPA s us z q,sigmaPermNodupListPA s us z q.symm⟩

theorem sigmaMemberSplitCF {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ pre suf,l=pre++a::suf := by
  induction h with | head l=>exact ⟨[],l,rfl⟩ | tail b h ih=>obtain ⟨pre,suf,e⟩:=ih;exact ⟨b::pre,suf,congrArg (List.cons b) e⟩

theorem sigmaMoveHeadCF {α:Type u} (a:α) (pre suf:List α) : (pre++a::suf).Perm (a::(pre++suf)) := by
  induction pre with | nil=>exact List.Perm.refl _ | cons b pre ih=>exact (List.Perm.cons b ih).trans (.swap _ _ _)

theorem sigmaPermExtPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) (l r:List α) (nl:l.Nodup) (nr:r.Nodup) (h:∀ a,a∈l↔a∈r) : l.Perm r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact .nil | cons a r=>exact False.elim (nomatch ((h a).mpr (.head _)))
  | cons a l ih=>
    obtain ⟨pre,suf,er⟩:=sigmaMemberSplitCF ((h a).mp (.head _))
    subst r
    have move:=sigmaMoveHeadCF a pre suf
    have nd:=sigmaPermNodupListPA s us z move nr
    have no:∀ x,x∈a::l↔x∈a::(pre++suf) := fun x=>⟨fun hx=>sigmaPermMemPA s us z move ((h x).mp hx),fun hx=>(h x).mpr (sigmaPermMemPA s us z move.symm hx)⟩
    obtain ⟨nleft,nl⟩:=(nodupConsPA s us z a l).mp nl
    obtain ⟨nright,nr⟩:=(nodupConsPA s us z a (pre++suf)).mp nd
    have eq:∀ x,x∈l↔x∈pre++suf := by
      intro x;constructor
      · intro hx;cases (basicConsMemPA s us z x a _).mp ((no x).mp (.tail _ hx)) with
        | inl ex=>exact False.elim (nleft (ex ▸ hx))
        | inr hx=>exact hx
      · intro hx;cases (basicConsMemPA s us z x a _).mp ((no x).mpr (.tail _ hx)) with
        | inl ex=>exact False.elim (nright (ex ▸ hx))
        | inr hx=>exact hx
    exact (List.Perm.cons a (ih _ nl nr eq)).trans move.symm


theorem sigmaFlattenKeyMemPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (L:List (List (Sigma β))) :
    a∈L.flatten.keys ↔ ∃ l,l∈L ∧ a∈l.keys := by
  induction L with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨l,h,_⟩=>nomatch h)⟩
  | cons l L ih=>
    change a∈(l++L.flatten).keys ↔ _
    rw [sigmaKeyAppendCF]
    constructor
    · intro h;cases (nodupAppendMemCF a l.keys L.flatten.keys).mp h with
      | inl h=>exact ⟨l,.head _,h⟩
      | inr h=>obtain ⟨r,hr,hk⟩:=ih.mp h;exact ⟨r,.tail _ hr,hk⟩
    · intro h;obtain ⟨r,hr,hk⟩:=h
      apply (nodupAppendMemCF a l.keys L.flatten.keys).mpr
      cases (basicConsMemPA s us z r l L).mp hr with
      | inl e=>exact Or.inl (e ▸ hk)
      | inr hr=>exact Or.inr (ih.mpr ⟨r,hr,hk⟩)

theorem sigmaNodupFlattenPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (L:List (List (Sigma β))) :
    L.flatten.NodupKeys ↔ (∀ l∈L,l.NodupKeys) ∧ List.Pairwise List.Disjoint (L.map List.keys) := by
  induction L with
  | nil=>exact ⟨(fun _=>⟨(fun _ h=>nomatch h),List.Pairwise.nil⟩),fun _=>List.Pairwise.nil⟩
  | cons l L ih=>
    change (l++L.flatten).keys.Nodup ↔ _
    rw [sigmaKeyAppendCF]
    constructor
    · intro h
      obtain ⟨nl,nt,d⟩:=(nodupAppendPA s us z l.keys L.flatten.keys).mp h
      obtain ⟨all,pw⟩:=ih.mp nt
      refine ⟨?_,List.Pairwise.cons ?_ pw⟩
      · intro r hr;cases (basicConsMemPA s us z r l L).mp hr with | inl e=>exact e.symm ▸ nl | inr hr=>exact all r hr
      · intro r hr a ha hb
        obtain ⟨q,hq,e⟩:=(basicMapMemPA s us z (List.keys (β:=β)) L r).mp hr
        exact d ha ((sigmaFlattenKeyMemPA s us z a L).mpr ⟨q,hq,e.symm ▸ hb⟩)
    · intro h
      have nl:l.NodupKeys:=h.1 _ (.head _)
      have all:∀ r∈L,r.NodupKeys:=fun r hr=>h.1 r (.tail _ hr)
      cases h.2 with | cons hd hp=>
        apply (nodupAppendPA s us z l.keys L.flatten.keys).mpr
        refine ⟨nl,ih.mpr ⟨all,hp⟩,?_⟩
        intro a ha hb
        obtain ⟨r,hr,hk⟩:=(sigmaFlattenKeyMemPA s us z a L).mp hb
        exact hd r.keys ((basicMapMemPA s us z (List.keys (β:=β)) L r.keys).mpr ⟨r,hr,rfl⟩) ha hk
end Peanlib.ScopeListSum
