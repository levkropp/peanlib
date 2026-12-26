namespace Peanlib.ScopeListSum
universe u v
theorem nodupFlattenMemCF {α:Type u} (L:List (List α)) (a:α) : a∈L.flatten ↔ ∃ l, l∈L ∧ a∈l := by
  induction L with
  | nil=>exact ⟨fun h=>(nomatch h),fun ⟨l,h,_⟩=>(nomatch h)⟩
  | cons l L ih=>
    change a∈l++L.flatten ↔ _
    constructor
    · intro h
      cases (nodupAppendMemCF a l L.flatten).mp h with
      | inl h=>exact ⟨l,List.Mem.head _,h⟩
      | inr h=>obtain ⟨t,ht,h⟩:=ih.mp h;exact ⟨t,List.Mem.tail _ ht,h⟩
    · intro h
      obtain ⟨t,ht,ha⟩:=h
      cases ht with
      | head=>exact (nodupAppendMemCF a l L.flatten).mpr (Or.inl ha)
      | tail _ ht=>exact (nodupAppendMemCF a l L.flatten).mpr (Or.inr (ih.mpr ⟨t,ht,ha⟩))
theorem nodupFlattenPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (L:List (List α)) :
    L.flatten.Nodup ↔ (∀ l∈L,l.Nodup) ∧ List.Pairwise List.Disjoint L := by
  induction L with
  | nil=>exact ⟨fun _=>⟨fun _ h=>(nomatch h),List.Pairwise.nil⟩,fun _=>List.Pairwise.nil⟩
  | cons l L ih=>
    change (l++L.flatten).Nodup ↔ _
    constructor
    · intro h
      obtain ⟨hl,hL,hd⟩:=(nodupAppendPA shift unshift zero l L.flatten).mp h
      obtain ⟨hLn,hLp⟩:=ih.mp hL
      constructor
      · intro t ht
        cases ht with
        | head=>exact hl
        | tail _ ht=>exact hLn _ ht
      · exact List.Pairwise.cons (fun t ht a ha hb=>hd ha ((nodupFlattenMemCF L a).mpr ⟨t,ht,hb⟩)) hLp
    · intro h
      cases h.2 with
      | cons hhead htail=>
        refine (nodupAppendPA shift unshift zero l L.flatten).mpr ⟨h.1 l (List.Mem.head _),ih.mpr ⟨fun t ht=>h.1 t (List.Mem.tail _ ht),htail⟩,?_⟩
        intro a ha hb
        obtain ⟨t,ht,hb⟩:=(nodupFlattenMemCF L a).mp hb
        exact hhead t ht ha hb
theorem nodupMapPairwiseCF {α:Type u} {β:Type v} (r:β→β→Prop) (f:α→β) (l:List α) :
    (l.map f).Pairwise r ↔ l.Pairwise (fun a b=>r (f a) (f b)) := by
  induction l with
  | nil=>exact ⟨fun _=>List.Pairwise.nil,fun _=>List.Pairwise.nil⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons hh ht=>exact List.Pairwise.cons (fun b hb=>hh _ (nodupMapMemToCF f hb)) (ih.mp ht)
    · intro h
      cases h with
      | cons hh ht=>
        apply List.Pairwise.cons _ (ih.mpr ht)
        intro x hx
        obtain ⟨b,hb,e⟩:=nodupMapMemFromCF f l x hx
        exact e ▸ hh b hb
theorem nodupFlatMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→List β) (l:List α) :
    (l.flatMap f).Nodup ↔ (∀ x∈l,(f x).Nodup) ∧ List.Pairwise (fun a b=>List.Disjoint (f a) (f b)) l := by
  change (l.map f).flatten.Nodup ↔ _
  have h:=nodupFlattenPA shift unshift zero (l.map f)
  constructor
  · intro g
    obtain ⟨gn,gp⟩:=h.mp g
    exact ⟨fun x hx=>gn _ (nodupMapMemToCF f hx),(nodupMapPairwiseCF List.Disjoint f l).mp gp⟩
  · intro g
    apply h.mpr
    refine ⟨?_,(nodupMapPairwiseCF List.Disjoint f l).mpr g.2⟩
    intro t ht
    obtain ⟨x,hx,e⟩:=nodupMapMemFromCF f l t ht
    exact e ▸ g.1 x hx
theorem nodupProductPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (t:List β) (hl:l.Nodup) (ht:t.Nodup) :
    (l.product t).Nodup := by
  change (l.flatMap (fun a=>t.map (fun b=>(a,b)))).Nodup
  apply (nodupFlatMapPA shift unshift zero (fun a=>t.map (fun b=>(a,b))) l).mpr
  constructor
  · intro a ha
    exact nodupMapOnPA shift unshift zero (fun b=>(a,b)) t (fun x hx y hy e=>congrArg Prod.snd e) ht
  · apply nodupPairwiseFromPA shift unshift zero l hl
    intro a ha b hb ne x xa xb
    obtain ⟨i,hi,e⟩:=nodupMapMemFromCF (fun y=>(a,y)) t x xa
    obtain ⟨j,hj,f⟩:=nodupMapMemFromCF (fun y=>(b,y)) t x xb
    exact ne (congrArg Prod.fst (e.trans f.symm))
theorem nodupFilterMapMemCF {α:Type u} {β:Type v} (f:α→Option β) (l:List α) (b:β) (h:b∈l.filterMap f) : ∃ a,a∈l ∧ b∈f a := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈(match f a with | none=>l.filterMap f | some x=>x::l.filterMap f) at h
    cases e:f a with
    | none=>
      rw [e] at h
      obtain ⟨x,hx,hm⟩:=ih h
      exact ⟨x,List.Mem.tail _ hx,hm⟩
    | some x=>
      rw [e] at h
      change b∈x::l.filterMap f at h
      cases h with
      | head=>exact ⟨a,List.Mem.head _,e ▸ rfl⟩
      | tail _ h=>obtain ⟨y,hy,hm⟩:=ih h;exact ⟨y,List.Mem.tail _ hy,hm⟩
theorem nodupFilterMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β) (l:List α)
    (inj:∀ a a' b,b∈f a→b∈f a'→a=a') (h:l.Nodup) : (l.filterMap f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨hn,hl⟩:=(nodupConsPA shift unshift zero a l).mp h
    change (match f a with | none=>l.filterMap f | some x=>x::l.filterMap f).Nodup
    cases e:f a with
    | none=>exact ih hl
    | some x=>
      apply (nodupConsPA shift unshift zero x (l.filterMap f)).mpr
      refine ⟨?_,ih hl⟩
      intro hx
      obtain ⟨b,hb,hm⟩:=nodupFilterMapMemCF f l x hx
      have hx' : x∈f a:=by rw [e];rfl
      exact hn ((inj b a x hm hx') ▸ hb)
theorem nodupSigmaPA {α:Type u} {σ:α→Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (t:∀ a,List (σ a)) (hl:l.Nodup) (ht:∀ a,(t a).Nodup) :
    (l.sigma t).Nodup := by
  change (l.flatMap (fun a=>(t a).map (Sigma.mk a))).Nodup
  apply (nodupFlatMapPA shift unshift zero (fun a=>(t a).map (Sigma.mk a)) l).mpr
  constructor
  · intro a ha
    exact nodupMapOnPA shift unshift zero (Sigma.mk a) (t a) (fun x hx y hy e=>eq_of_heq (Sigma.mk.inj e).2) (ht a)
  · apply nodupPairwiseFromPA shift unshift zero l hl
    intro a ha b hb ne x xa xb
    obtain ⟨i,hi,e⟩:=nodupMapMemFromCF (Sigma.mk a) (t a) x xa
    obtain ⟨j,hj,f⟩:=nodupMapMemFromCF (Sigma.mk b) (t b) x xb
    exact ne (congrArg Sigma.fst (e.trans f.symm))
theorem nodupPmapMemCF {α:Type u} {β:Type v} {P:α→Prop} (f:∀ a,P a→β) (l:List α) (H:∀ a,a∈l→P a) (b:β) (h:b∈l.pmap f H) : ∃ a,∃ ha:a∈l,f a (H a ha)=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈f a (H a (List.Mem.head _))::l.pmap f (fun a h=>H a (List.Mem.tail _ h)) at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h=>
      obtain ⟨x,hx,e⟩:=ih _ h
      exact ⟨x,List.Mem.tail _ hx,e⟩
theorem nodupPmapPA {α:Type u} {β:Type v} {P:α→Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:∀ a,P a→β) (l:List α) (H:∀ a,a∈l→P a)
    (inj:∀ a ha b hb,f a ha=f b hb→a=b) (h:l.Nodup) : (l.pmap f H).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hl⟩:=(nodupConsPA shift unshift zero a l).mp h
    change (f a (H a (List.Mem.head _))::l.pmap f (fun a h=>H a (List.Mem.tail _ h))).Nodup
    apply (nodupConsPA shift unshift zero _ _).mpr
    refine ⟨?_,ih _ hl⟩
    intro hm
    obtain ⟨b,hb,e⟩:=nodupPmapMemCF f l (fun a h=>H a (List.Mem.tail _ h)) _ hm
    exact na ((inj b _ a _ e) ▸ hb)
theorem nodupAttachMapCF {α:Type u} {P:α→Prop} (l:List α) (H:∀ a,a∈l→P a) :
    ((l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).map Subtype.val)=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) (ih _)
theorem nodupAttachPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.attach.Nodup ↔ l.Nodup := by
  change (l.pmap (fun a h=>(⟨a,h⟩:{x // x∈l})) (fun a h=>h)).Nodup ↔ l.Nodup
  constructor
  · intro h
    have hm:=nodupMapOnPA shift unshift zero (fun x:{x // x∈l}=>x.val) _ (fun x hx y hy e=>Subtype.ext e) h
    exact nodupAttachMapCF l (fun a h=>h) ▸ hm
  · intro h
    exact nodupPmapPA shift unshift zero (fun a ha=>(⟨a,ha⟩:{x // x∈l})) l (fun a h=>h) (fun a ha b hb e=>congrArg Subtype.val e) h
end Peanlib.ScopeListSum
