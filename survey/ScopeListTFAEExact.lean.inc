
namespace Peanlib.ScopeListSum
universe u
theorem tfaeNilPA (shift:VecShift) (zero:VecZero) : List.TFAE [] := by
  intro p hp
  obtain ⟨i,_⟩:=basicMemGetPA shift zero hp
  exact False.elim (Nat.not_lt_zero _ i.isLt)
theorem tfaeSinglePA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:Prop) : List.TFAE [p] := by
  intro a ha b hb
  cases (basicConsMemPA shift unshift zero a p []).mp ha with
  | inl e=>
    cases (basicConsMemPA shift unshift zero b p []).mp hb with
    | inl e₂=>exact e ▸ e₂ ▸ Iff.rfl
    | inr hb=>nomatch hb
  | inr ha=>nomatch ha
theorem tfaeConsMemPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {a b:Prop} {l:List Prop} (h:b∈l) :
    List.TFAE (a::l)↔(a↔b)∧List.TFAE l := by
  constructor
  · intro H
    exact ⟨H a (List.Mem.head l) b (List.Mem.tail a h),fun x hx y hy=>H x (List.Mem.tail a hx) y (List.Mem.tail a hy)⟩
  · intro ⟨ab,H⟩ p hp q hq
    cases (basicConsMemPA shift unshift zero p a l).mp hp with
    | inl e=>
      cases (basicConsMemPA shift unshift zero q a l).mp hq with
      | inl e₂=>exact e ▸ e₂ ▸ Iff.rfl
      | inr hq=>exact e ▸ ab.trans (H b h q hq)
    | inr hp=>
      cases (basicConsMemPA shift unshift zero q a l).mp hq with
      | inl e=>exact e ▸ (ab.trans (H b h p hp)).symm
      | inr hq=>exact H p hp q hq
theorem tfaeOfForallPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (b:Prop) (l:List Prop) (h:∀ a∈l,a↔b) : List.TFAE l := by
  intro p hp q hq
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hp
  obtain ⟨j,ej⟩:=basicMemGetPA shift zero hq
  exact e ▸ ej ▸ ((h _ (basicGetMemPA unshift l i)).trans (h _ (basicGetMemPA unshift l j)).symm)
theorem tfaeLastMemPA {α:Type u} (unshift:VecUnshift) (b:α) (l:List α) : l.getLastD b∈b::l := by
  cases l with
  | nil=>exact List.Mem.head _
  | cons c l=>
    have hi:=basicLastBoundCF (c::l) (fun e=>by cases e)
    have e:=basicLastReadPA unshift (c::l) hi
    have hm:(c::l).get ⟨(c::l).length-1,hi⟩∈c::l:=basicGetMemPA unshift _ _
    have hm2:(c::l).getLast (basicLastNeCF (c::l) hi)∈c::l:=e ▸ hm
    exact List.Mem.tail b hm2
theorem tfaeLastRecCF {α:Type u} (b c:α) (l:List α) : (c::l).getLastD b=l.getLastD c := by cases l <;> rfl
theorem tfaeCyclePA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:Prop) (l:List Prop)
    (hc:List.IsChain (fun p q:Prop=>p→q) (a::b::l)) (hl:l.getLastD b→a) : List.TFAE (a::b::l) := by
  induction l generalizing a b with
  | nil=>
    cases hc with
    | cons_cons ab _=>exact (tfaeConsMemPA shift unshift zero (List.Mem.head [])).mpr ⟨⟨ab,hl⟩,tfaeSinglePA shift unshift zero b⟩
  | cons c l ih=>
    cases hc with
    | cons_cons ab hc=>
      cases hc with
      | cons_cons bc hc=>
        have hlast:l.getLastD c→a:=(tfaeLastRecCF b c l) ▸ hl
        have H:=ih b c (List.IsChain.cons_cons bc hc) (fun h=>ab (hlast h))
        have fromC:c→l.getLastD c:=(H c (List.Mem.tail b (List.Mem.head _)) _ (List.Mem.tail b (tfaeLastMemPA unshift c l))).mp
        exact (tfaeConsMemPA shift unshift zero (List.Mem.head _)).mpr ⟨⟨ab,fun hb=>hlast (fromC (bc hb))⟩,H⟩
theorem tfaeOutPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List Prop} (h:l.TFAE)
    (n₁ n₂:Nat) {a b:Prop} (h₁:l.rotGetOpt n₁=some a) (h₂:l.rotGetOpt n₂=some b) : a↔b := by
  obtain ⟨i,e⟩:=basicOptSomePA shift zero l n₁ a h₁
  obtain ⟨j,ej⟩:=basicOptSomePA shift zero l n₂ b h₂
  exact e ▸ ej ▸ h _ (basicGetMemPA unshift l ⟨n₁,i⟩) _ (basicGetMemPA unshift l ⟨n₂,j⟩)
theorem tfaeForallPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (α→Prop))
    (H:∀ a:α,(l.map (fun p=>p a)).TFAE) : (l.map (fun p=>∀ a,p a)).TFAE := by
  intro p hp q hq
  obtain ⟨f,hf,ef⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hp
  obtain ⟨g,hg,eg⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hq
  have hb (a:α):f a↔g a:=H a _ ((basicMapMemPA shift unshift zero _ _ _).mpr ⟨f,hf,rfl⟩) _ ((basicMapMemPA shift unshift zero _ _ _).mpr ⟨g,hg,rfl⟩)
  exact ef ▸ eg ▸ ⟨fun h a=>(hb a).mp (h a),fun h a=>(hb a).mpr (h a)⟩
theorem tfaeExistsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (α→Prop))
    (H:∀ a:α,(l.map (fun p=>p a)).TFAE) : (l.map (fun p=>∃ a,p a)).TFAE := by
  intro p hp q hq
  obtain ⟨f,hf,ef⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hp
  obtain ⟨g,hg,eg⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hq
  have hb (a:α):f a↔g a:=H a _ ((basicMapMemPA shift unshift zero _ _ _).mpr ⟨f,hf,rfl⟩) _ ((basicMapMemPA shift unshift zero _ _ _).mpr ⟨g,hg,rfl⟩)
  exact ef ▸ eg ▸ ⟨fun ⟨a,h⟩=>⟨a,(hb a).mp h⟩,fun ⟨a,h⟩=>⟨a,(hb a).mpr h⟩⟩
theorem tfaeNotPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List Prop} (H:l.TFAE) : (l.map Not).TFAE := by
  intro p hp q hq
  obtain ⟨f,hf,ef⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hp
  obtain ⟨g,hg,eg⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hq
  have h:=H f hf g hg
  exact ef ▸ eg ▸ ⟨fun nf hg=>nf (h.mpr hg),fun ng hf=>ng (h.mp hf)⟩
end Peanlib.ScopeListSum
