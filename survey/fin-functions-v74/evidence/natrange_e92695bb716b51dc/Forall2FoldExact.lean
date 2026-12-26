import Forall2MapExact
import ReplicateExact
import PrefixExact
namespace Peanlib.Forall2FoldExact
open Peanlib.NatRangeExact Peanlib.Forall2IndexExact Peanlib.Forall2MapExact Peanlib.InitsTailsExact Peanlib.ReplicateExact Peanlib.PrefixExact

theorem zipAppendAligned {α:Type u} {β:Type v} (l s:List α) (r t:List β) (h:l.length=r.length) : (l++s).zip (r++t)=l.zip r++s.zip t := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with | nil=>exact False.elim (Nat.noConfusion h) | cons b r=>exact congrArg (List.cons (a,b)) (ih r (Nat.succ.inj h))

theorem appendRel (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) (h:List.Forall₂ R l r) (s:List α) (t:List β) (g:List.Forall₂ R s t) : List.Forall₂ R (l++s) (r++t) := by
  apply (zipIff c R _ _).mpr
  have e:=lengthEq c h;have f:=lengthEq c g
  refine ⟨(appendLen l s).trans ((congrArg₂ Nat.add e f).trans (appendLen r t).symm),?_⟩
  intro a b hm
  rw [zipAppendAligned l s r t e] at hm
  exact (appendMem _ _ _ hm).elim (zipRelationPA c h) (zipRelationPA c g)

theorem flattenRel (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List (List α)) (r:List (List β)) (h:List.Forall₂ (List.Forall₂ R) l r) : List.Forall₂ R l.flatten r.flatten := by
  induction h with
  | nil=>exact .nil
  | cons h1 h2 ih=>exact appendRel c R _ _ h1 _ _ ih

theorem flatMapRel (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (R:α→β→Prop) (S:γ→δ→Prop) (l:List α) (r:List β) (h:List.Forall₂ R l r) (f:α→List γ) (g:β→List δ) (hf:Relator.LiftFun R (List.Forall₂ S) f g) : List.Forall₂ S (l.flatMap f) (r.flatMap g) := flattenRel c S _ _ (mapRel c R (List.Forall₂ S) f g hf l r h)

theorem memRel (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.BiUnique R) {a:α} {b:β} (hab:R a b) (l:List α) (r:List β) (h:List.Forall₂ R l r) : a∈l↔b∈r := by
  constructor
  · intro ha
    obtain ⟨i,e⟩:=memGet ha
    have hi:=Eq.mp (congrArg (Nat.lt i.val) (lengthEq c h)) i.isLt
    have rel:=getRelation c h i.val i.isLt hi
    have eq:=hr.2 (e ▸ rel) hab
    exact eq ▸ getMem r ⟨i.val,hi⟩
  · intro hb
    obtain ⟨i,e⟩:=memGet hb
    have hi:=Eq.mpr (congrArg (Nat.lt i.val) (lengthEq c h)) i.isLt
    have rel:=getRelation c h i.val hi i.isLt
    have eq:=hr.1 (e ▸ rel) hab
    exact eq ▸ getMem l ⟨i.val,hi⟩

theorem filterRel (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (p:α→Bool) (q:β→Bool) (hpq:Relator.LiftFun R Iff (fun x=>p x=true) (fun x=>q x=true)) (l:List α) (r:List β) (h:List.Forall₂ R l r) : List.Forall₂ R (l.filter p) (r.filter q) := by
  induction h with
  | nil=>exact .nil
  | @cons a b l r hab ht ih=>
    have e:=hpq hab
    cases ha:p a with
    | true=>
      have hb:q b=true:=e.mp ha
      change List.Forall₂ R (bif p a then a::l.filter p else l.filter p) (bif q b then b::r.filter q else r.filter q)
      rw [ha,hb]
      exact appendRel c R [a] [b] (.cons hab .nil) _ _ ih
    | false=>
      have hb:q b=false:=by cases hq:q b with | false=>rfl | true=>exact False.elim (Bool.noConfusion (ha.symm.trans (e.mpr hq)))
      change List.Forall₂ R (bif p a then a::l.filter p else l.filter p) (bif q b then b::r.filter q else r.filter q)
      rw [ha,hb]
      exact ih

theorem filterMapRel (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (R:α→β→Prop) (S:γ→δ→Prop) (f:α→Option γ) (g:β→Option δ) (hfg:Relator.LiftFun R (Option.Rel S) f g) (l:List α) (r:List β) (h:List.Forall₂ R l r) : List.Forall₂ S (l.filterMap f) (r.filterMap g) := by
  induction h with
  | nil=>exact .nil
  | @cons a b l r hab ht ih=>
    have rel:=hfg hab
    cases hf:f a with
    | none=>
      cases hg:g b with
      | none=>change List.Forall₂ S (match f a with | none=>l.filterMap f | some x=>x::l.filterMap f) (match g b with | none=>r.filterMap g | some y=>y::r.filterMap g);rw [hf,hg];exact ih
      | some y=>rw [hf,hg] at rel;cases rel
    | some x=>
      cases hg:g b with
      | none=>rw [hf,hg] at rel;cases rel
      | some y=>
        rw [hf,hg] at rel
        cases rel with
        | some h=>
          change List.Forall₂ S (match f a with | none=>l.filterMap f | some x=>x::l.filterMap f) (match g b with | none=>r.filterMap g | some y=>y::r.filterMap g)
          rw [hf,hg];exact appendRel c S [x] [y] (.cons h .nil) _ _ ih

theorem foldLeft (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (R:α→β→Prop) (S:γ→δ→Prop) (f:γ→α→γ) (g:δ→β→δ) (hf:Relator.LiftFun S (Relator.LiftFun R S) f g) (x:γ) (y:δ) (hxy:S x y) (l:List α) (r:List β) (h:List.Forall₂ R l r) : S (l.foldl f x) (r.foldl g y) := by
  induction h generalizing x y with
  | nil=>exact hxy
  | @cons a b l r hab ht ih=>
    have ha:=getRelation c (List.Forall₂.cons hab ht) 0 (Nat.succ_pos _) (Nat.succ_pos _)
    exact ih (f x a) (g y b) (hf hxy ha)

theorem foldRight (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (R:α→β→Prop) (S:γ→δ→Prop) (f:α→γ→γ) (g:β→δ→δ) (hf:Relator.LiftFun R (Relator.LiftFun S S) f g) (x:γ) (y:δ) (hxy:S x y) (l:List α) (r:List β) (h:List.Forall₂ R l r) : S (l.foldr f x) (r.foldr g y) := by
  induction h with
  | nil=>exact hxy
  | @cons a b l r hab ht ih=>
    have ha:=getRelation c (List.Forall₂.cons hab ht) 0 (Nat.succ_pos _) (Nat.succ_pos _)
    exact hf ha ih

theorem nilSub {α:Type u} (l:List α) : List.Sublist [] l := by induction l with | nil=>exact .slnil | cons a l ih=>exact .cons a ih

theorem subRef {α:Type u} (l:List α) : List.Sublist l l := by induction l with | nil=>exact .slnil | cons a l ih=>exact .cons_cons a ih

theorem sublistIff (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) : List.SublistForall₂ R l r ↔ ∃ s,List.Forall₂ R l s∧List.Sublist s r := by
  constructor
  · intro h
    induction h with
    | nil=>exact ⟨[],.nil,nilSub _⟩
    | @cons a b l r hab ht ih=>obtain ⟨s,hs,hsr⟩:=ih;exact ⟨b::s,.cons hab hs,.cons_cons b hsr⟩
    | @cons_right b l r ht ih=>obtain ⟨s,hs,hsr⟩:=ih;exact ⟨s,hs,.cons b hsr⟩
  · intro h
    obtain ⟨s,hls,hsr⟩:=h
    induction hsr generalizing l with
    | slnil=>have e:=(nilRight c R l).mp hls;subst l;exact .nil
    | cons b ht ih=>exact .cons_right (ih l hls)
    | cons_cons b ht ih=>
      obtain ⟨a,t,hab,ht',e⟩:=(consRight c R b _ l).mp hls
      subst l
      exact .cons hab (ih t ht')

theorem sublistRefl (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l r:List α) (h:List.Sublist l r) : List.SublistForall₂ R l r := (sublistIff c R l r).mpr ⟨l,reflexive c R l,h⟩

theorem tailSublist (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l:List α) : List.SublistForall₂ R l.tail l := by
  cases l with | nil=>exact sublistRefl c R [] [] .slnil | cons a l=>exact sublistRefl c R l (a::l) (.cons a (subRef l))

theorem subMapLeft (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (R:α→β→Prop) (f:γ→α) (l:List γ) (r:List β) : List.SublistForall₂ R (l.map f) r ↔ List.SublistForall₂ (fun a b=>R (f a) b) l r := by
  constructor
  · intro h;obtain ⟨s,hs,hsr⟩:=(sublistIff c R _ r).mp h;exact (sublistIff c _ l r).mpr ⟨s,(mapLeft c R f l s).mp hs,hsr⟩
  · intro h;obtain ⟨s,hs,hsr⟩:=(sublistIff c _ l r).mp h;exact (sublistIff c R _ r).mpr ⟨s,(mapLeft c R f l s).mpr hs,hsr⟩

theorem subMap {α:Type u} {β:Type v} (f:α→β) {l r:List α} (h:List.Sublist l r) : List.Sublist (l.map f) (r.map f) := by induction h with | slnil=>exact .slnil | cons a h ih=>exact .cons (f a) ih | cons_cons a h ih=>exact .cons_cons (f a) ih

theorem subMapOrigin {α:Type u} {β:Type v} (f:α→β) (r:List α) (s:List β) (h:List.Sublist s (r.map f)) : ∃ t,List.Sublist t r∧t.map f=s := by
  induction r generalizing s with
  | nil=>cases h;exact ⟨[],.slnil,rfl⟩
  | cons a r ih=>
    cases h with
    | cons b h=>obtain ⟨t,ht,e⟩:=ih s h;exact ⟨t,.cons a ht,e⟩
    | cons_cons b h=>obtain ⟨t,ht,e⟩:=ih _ h;exact ⟨a::t,.cons_cons a ht,congrArg (List.cons (f a)) e⟩

theorem subMapRight (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (R:α→β→Prop) (f:γ→β) (l:List α) (r:List γ) : List.SublistForall₂ R l (r.map f) ↔ List.SublistForall₂ (fun a b=>R a (f b)) l r := by
  constructor
  · intro h
    obtain ⟨s,hs,hsr⟩:=(sublistIff c R l _).mp h
    obtain ⟨t,ht,e⟩:=subMapOrigin f r s hsr
    exact (sublistIff c _ l r).mpr ⟨t,(mapRight c R f l t).mp (Eq.mpr (congrArg (List.Forall₂ R l) e) hs),ht⟩
  · intro h
    obtain ⟨s,hs,hsr⟩:=(sublistIff c _ l r).mp h
    exact (sublistIff c R l _).mpr ⟨s.map f,(mapRight c R f l s).mpr hs,subMap f hsr⟩

#print axioms nilSub
#print axioms subRef
#print axioms sublistIff
#print axioms sublistRefl
#print axioms tailSublist
#print axioms subMapLeft
#print axioms subMap
#print axioms subMapOrigin
#print axioms subMapRight
#print axioms zipAppendAligned
#print axioms appendRel
#print axioms flattenRel
#print axioms flatMapRel
#print axioms memRel
#print axioms filterRel
#print axioms filterMapRel
#print axioms foldLeft
#print axioms foldRight
end Peanlib.Forall2FoldExact
