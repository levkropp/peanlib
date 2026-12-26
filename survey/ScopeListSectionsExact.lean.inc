
namespace Peanlib.ScopeListSum
universe u v w z
theorem sectionsMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (L:List (List α)) (f:List α) :
    f∈List.sections L↔List.Forall₂ (fun a l=>a∈l) f L := by
  induction L generalizing f with
  | nil =>
    constructor
    · intro h
      cases h with
      | head=>exact .nil
      | tail _ h=>nomatch h
    · intro h
      cases h; exact List.Mem.head _
  | cons l L ih=>
    change f∈(List.sections L).flatMap (fun t=>l.map (fun a=>a::t))↔_
    constructor
    · intro h
      obtain ⟨t,ht,hf⟩:=(permFlatMemPA shift unshift zero outside _ _ _).mp h
      obtain ⟨a,ha,e⟩:=(basicMapMemPA shift unshift zero _ _ _).mp hf
      exact e ▸ permRelConsPA shift unshift zero ha ((ih t).mp ht)
    · intro h
      cases h with
      | cons ha htail=>
        exact (permFlatMemPA shift unshift zero outside _ _ _).mpr
          ⟨_,(ih _).mpr htail,(basicMapMemPA shift unshift zero _ _ _).mpr ⟨_,ha,rfl⟩⟩
theorem secMapRelPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z}
    (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→β→Prop} {s:γ→δ→Prop} {l:List α} {t:List β} (h:List.Forall₂ r l t)
    (f:α→γ) (g:β→δ) (hs:∀ a b,r a b→s (f a) (g b)) :
    List.Forall₂ s (l.map f) (t.map g) := by
  induction h with
  | nil=>exact .nil
  | cons hab ht ih=>exact permRelConsPA shift unshift zero (hs _ _ hab) ih
theorem secAppendRelCF {α:Type u} {β:Type v} {r:α→β→Prop} {l:List α} {t:List β} {l':List α} {t':List β}
    (h:List.Forall₂ r l t) (h':List.Forall₂ r l' t') : List.Forall₂ r (l++l') (t++t') := by
  induction h with
  | nil=>exact h'
  | cons hab ht ih=>exact List.Forall₂.cons hab ih
theorem secFlatRelPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z}
    (_shift:VecShift) (_unshift:VecUnshift) (_zero:VecZero) {r:α→β→Prop} {s:γ→δ→Prop} {l:List α} {t:List β} (h:List.Forall₂ r l t)
    (f:α→List γ) (g:β→List δ) (hs:∀ a b,r a b→List.Forall₂ s (f a) (g b)) :
    List.Forall₂ s (l.flatMap f) (t.flatMap g) := by
  induction h with
  | nil=>exact .nil
  | cons hab ht ih=>
    exact secAppendRelCF (hs _ _ hab) ih
theorem sectionsRelPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    {r:α→β→Prop} {L:List (List α)} {M:List (List β)} (h:List.Forall₂ (List.Forall₂ r) L M) :
    List.Forall₂ (List.Forall₂ r) (List.sections L) (List.sections M) := by
  induction h with
  | nil=>exact List.Forall₂.cons .nil .nil
  | @cons l m L M hl hLM ih=>
    change List.Forall₂ (List.Forall₂ r) ((List.sections L).flatMap (fun t=>l.map (fun a=>a::t))) ((List.sections M).flatMap (fun t=>m.map (fun b=>b::t)))
    exact secFlatRelPA shift unshift zero ih _ _ (fun s t ht=>secMapRelPA shift unshift zero hl _ _ (fun a b hab=>permRelConsPA shift unshift zero hab ht))
end Peanlib.ScopeListSum
