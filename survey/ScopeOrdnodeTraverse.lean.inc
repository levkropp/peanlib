namespace Peanlib.OrdnodeTraverse
open Ordnode Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative

theorem trShift (c:Cert) : VecShift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad)))
theorem trUnshift (c:Cert) : VecUnshift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad))))
theorem trZero (c:Cert) : VecZero := by intro n bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n bad)))))
theorem trOutside (c:Cert) : BasicOutside := by intro n i h bad;exact c (fun _ r=>r (fun law _=>law n i h bad))

theorem foldrTraversePA (c:Cert) {α:Type u} (t:Ordnode α) (z:List α) : t.foldr List.cons z=t.toList++z := by
  induction t generalizing z with
  | nil=>rfl
  | node s l x r ihl ihr=>
    change l.foldr List.cons (x::r.foldr List.cons z)=l.foldr List.cons (x::r.toList)++z
    calc
      _ = l.toList++(x::r.foldr List.cons z) := ihl _
      _ = l.toList++(x::(r.toList++z)) := congrArg (fun q=>l.toList++(x::q)) (ihr z)
      _ = (l.toList++(x::r.toList))++z := (basicAppendAssocPA (trShift c) (trZero c) l.toList (x::r.toList) z).symm
      _ = _ := congrArg (fun t=>t++z) (ihl (x::r.toList)).symm

theorem toListNodePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.node s l x r).toList=l.toList++x::r.toList :=
  foldrTraversePA c l (x::r.toList)

theorem memNodePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) (a:α) : a∈(Ordnode.node s l x r).toList↔a∈l.toList∨a=x∨a∈r.toList := by
  rw [toListNodePA c]
  exact (basicAppendMemPA (trShift c) (trUnshift c) (trZero c) (trOutside c) l.toList (x::r.toList) a).trans
    ⟨fun h=>h.elim Or.inl (fun k=>Or.inr ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a x r.toList).mp k)),
     fun h=>h.elim Or.inl (fun k=>Or.inr ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a x r.toList).mpr k))⟩

theorem allTraversePA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) : t.All p ↔ ∀ a,a∈t.toList → p a := by
  induction t with
  | nil=>
    constructor
    · intro _ _ h;nomatch h
    · intro _;exact ⟨⟩
  | node s l x r ihl ihr=>
    constructor
    · intro h a hm;rcases (memNodePA c s l x r a).mp hm with hL|hX|hR
      · exact ihl.mp h.1 a hL
      · exact hX.symm ▸ h.2.1
      · exact ihr.mp h.2.2 a hR
    · intro h;exact ⟨ihl.mpr (fun a hm=>h a ((memNodePA c s l x r a).mpr (Or.inl hm))),h x ((memNodePA c s l x r x).mpr (Or.inr (Or.inl rfl))),ihr.mpr (fun a hm=>h a ((memNodePA c s l x r a).mpr (Or.inr (Or.inr hm))))⟩

theorem anyTraversePA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) : t.Any p ↔ ∃ a,a∈t.toList ∧ p a := by
  induction t with
  | nil=>exact ⟨fun h=>False.elim h,fun ⟨_,h,_⟩=>nomatch h⟩
  | node s l x r ihl ihr=>
    constructor
    · intro h;rcases h with hL|hX|hR
      · obtain ⟨a,hm,hp⟩:=ihl.mp hL;exact ⟨a,(memNodePA c s l x r a).mpr (Or.inl hm),hp⟩
      · exact ⟨x,(memNodePA c s l x r x).mpr (Or.inr (Or.inl rfl)),hX⟩
      · obtain ⟨a,hm,hp⟩:=ihr.mp hR;exact ⟨a,(memNodePA c s l x r a).mpr (Or.inr (Or.inr hm)),hp⟩
    · rintro ⟨a,hm,hp⟩;rcases (memNodePA c s l x r a).mp hm with hL|hX|hR
      · exact Or.inl (ihl.mpr ⟨a,hL,hp⟩)
      · exact Or.inr (Or.inl (hX ▸ hp))
      · exact Or.inr (Or.inr (ihr.mpr ⟨a,hR,hp⟩))

theorem ememTraversePA (c:Cert) {α:Type u} (a:α) (t:Ordnode α) : Ordnode.Emem a t↔a∈t.toList := by
  constructor
  · intro h;obtain ⟨b,hm,hp⟩:=(anyTraversePA c (Eq a) t).mp h;exact hp.symm ▸ hm
  · intro h;exact (anyTraversePA c (Eq a) t).mpr ⟨a,h,rfl⟩

theorem allEmemPA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) : t.All p↔∀ a,Ordnode.Emem a t→p a :=
  (allTraversePA c p t).trans ⟨fun h a hm=>h a ((ememTraversePA c a t).mp hm),fun h a hm=>h a ((ememTraversePA c a t).mpr hm)⟩

theorem anyEmemPA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) : t.Any p↔∃ a,Ordnode.Emem a t∧p a :=
  (anyTraversePA c p t).trans ⟨fun ⟨a,hm,hp⟩=>⟨a,(ememTraversePA c a t).mpr hm,hp⟩,fun ⟨a,hm,hp⟩=>⟨a,(ememTraversePA c a t).mp hm,hp⟩⟩

theorem ememAllPA (c:Cert) {α:Type u} (a:α) (t:Ordnode α) : Ordnode.Emem a t↔∀ p,t.All p→p a :=
  ⟨fun h p hp=>(allEmemPA c p t).mp hp a h,fun h=>h _ ((allEmemPA c (fun b=>Ordnode.Emem b t) t).mpr (fun _ hm=>hm))⟩

theorem lengthRealPA (c:Cert) {α:Type u} (t:Ordnode α) : t.toList.length=t.realSize := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>rw [toListNodePA c,rotAppendLen];change l.toList.length+r.toList.length.succ=l.realSize+r.realSize+1;rw [ihl,ihr];rfl

theorem realSizeCF {α:Type u} (t:Ordnode α) (h:t.Sized) : t.realSize=t.size := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change l.realSize+r.realSize+1=s;rw [ihl h.2.1,ihr h.2.2];exact h.1.symm

theorem lengthSizedPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.toList.length=t.size := (lengthRealPA c t).trans (realSizeCF t h)

theorem equivListPA (c:Cert) {α:Type u} (l r:Ordnode α) (hl:l.Sized) (hr:r.Sized) : Ordnode.Equiv l r↔l.toList=r.toList :=
  ⟨fun h=>h.2,fun h=>⟨(lengthSizedPA c l hl).symm.trans ((congrArg List.length h).trans (lengthSizedPA c r hr)),h⟩⟩
end Peanlib.OrdnodeTraverse
