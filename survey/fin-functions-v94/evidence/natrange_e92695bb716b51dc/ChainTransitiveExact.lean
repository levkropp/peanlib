import ChainTransportExact
import Mathlib.Data.List.Forall2
namespace Peanlib.ChainTransitiveExact
open Peanlib.NatRangeExact Peanlib.ChainSliceExact Peanlib.ChainTransportExact
theorem relCons (c:RangeCert) {α:Type u} (R:α→α→Prop) [Trans R R R] (a b:α)
    (l:List α) (h:(a::l).IsChain R) (hb:b∈l) : R a b := by
  induction l generalizing a with
  | nil=>exact False.elim (nomatch hb)
  | cons x l ih=>
    cases hb with
    | head=>exact headRel c R a _ l h
    | tail _ hb=>exact Trans.trans (headRel c R a _ l h) (ih x (chainTail c R _ h) hb)
theorem subMem {α:Type u} {a:α} {l r:List α} (h:l.Sublist r) (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch ha)
  | cons b h ih=>exact .tail b (ih ha)
  | cons_cons b h ih=>cases ha with | head=>exact .head _ | tail _ hx=>exact .tail b (ih hx)
theorem sublistChain (c:RangeCert) {α:Type u} (R:α→α→Prop) [Trans R R R]
    {l r:List α} (h:l.Sublist r) (hr:r.IsChain R) : l.IsChain R := by
  induction h with
  | slnil=>exact .nil
  | cons a h ih=>exact ih (chainTail c R _ hr)
  | @cons_cons l r a h ih=>
    cases l with
    | nil=>exact .singleton _
    | cons b l=>exact .cons_cons (relCons c R a b r hr (subMem h (.head _))) (ih (chainTail c R _ hr))
theorem relHeadQ (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α)
    (h:(a::l).IsChain R) (b:α) (hb:b∈l.head?) : R a b := by
  cases l with
  | nil=>exact False.elim (nomatch hb)
  | cons x l=>cases hb;exact headRel c R a _ l h
theorem consQ (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α)
    (h:l.IsChain R) (H:∀ b∈l.head?,R a b) : (a::l).IsChain R := by
  apply (Peanlib.ChainReverseExact.adjacentIff c R (a::l)).mpr
  intro x y p s e
  cases p with
  | nil=>
    cases List.cons.inj e with | intro ex el=>subst x;subst l;exact H y rfl
  | cons z p=>
    exact (Peanlib.ChainReverseExact.adjacentIff c R l).mp h (List.cons.inj e).2
theorem consIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α) :
    (a::l).IsChain R↔(∀ b∈l.head?,R a b)∧l.IsChain R :=
  ⟨fun h=>⟨relHeadQ c R a l h,chainTail c R _ h⟩,fun h=>consQ c R a l h.2 h.1⟩
theorem relHead (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α)
    (h:l≠[]) (hl:l.IsChain R) (hr:R a (l.head h)) : (a::l).IsChain R :=
  consQ c R a l hl (fun b hb=>by
    cases l with
    | nil=>exact False.elim (h rfl)
    | cons x l=>cases hb;exact hr)
theorem headImp (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α) (l:List α)
    (H:∀ {x},R a x→R b x) (h:(a::l).IsChain R) : (b::l).IsChain R :=
  consQ c R b l (chainTail c R _ h) (fun x hx=>H (relHeadQ c R a l h x hx))
theorem pairIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α) :
    ([a,b]:List α).IsChain R↔R a b :=
  ⟨headRel c R a b [],fun h=>.cons_cons h (.singleton _)⟩
theorem consCases (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α) :
    (a::l).IsChain R↔l=[] ∨ ∃ b r,R a b∧(b::r).IsChain R∧l=b::r := by
  constructor
  · intro h
    cases l with
    | nil=>exact .inl rfl
    | cons b r=>exact .inr ⟨b,r,headRel c R a b r h,chainTail c R _ h,rfl⟩
  · intro h
    cases h with
    | inl e=>subst l;exact .singleton _
    | inr h=>obtain ⟨b,r,h1,h2,e⟩:=h;subst l;exact .cons_cons h1 h2
theorem forall2Iff (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) :
    l.IsChain R↔List.Forall₂ R l.dropLast l.tail := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>.nil⟩
  | cons a l ih=>
    cases l with
    | nil=>exact ⟨fun _=>.nil,fun _=>.singleton _⟩
    | cons b l=>
      change (a::b::l).IsChain R↔List.Forall₂ R (a::(b::l).dropLast) (b::l)
      constructor
      · intro h
        exact .cons (headRel c R a b l h) (ih.mp (chainTail c R _ h))
      · intro h
        cases h with | cons hr ht=>exact .cons_cons hr (ih.mpr ht)
theorem forall2ConsIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α) :
    (a::l).IsChain R↔l=[]∨List.Forall₂ R (a::l.dropLast) l := by
  cases l with
  | nil=>exact ⟨fun _=>.inl rfl,fun _=>.singleton _⟩
  | cons b l=>
    have e:=forall2Iff c R (a::b::l)
    exact ⟨fun h=>.inr (e.mp h),fun h=>match h with | .inl h=>False.elim (nomatch h) | .inr h=>e.mpr h⟩
theorem dropLastAppOne {α:Type u} (l:List α) (b:α) : (l++[b]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons x l=>exact congrArg (List.cons a) ih
theorem forall2AppendOne (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α) (l:List α) :
    ((a::l)++[b]).IsChain R↔List.Forall₂ R (a::l) (l++[b]) := by
  have e:=forall2Iff c R ((a::l)++[b])
  rw [dropLastAppOne] at e
  exact e
end Peanlib.ChainTransitiveExact
#print axioms Peanlib.ChainTransitiveExact.relCons
#print axioms Peanlib.ChainTransitiveExact.sublistChain
#print axioms Peanlib.ChainTransitiveExact.relHeadQ
#print axioms Peanlib.ChainTransitiveExact.consQ
#print axioms Peanlib.ChainTransitiveExact.consIff
#print axioms Peanlib.ChainTransitiveExact.relHead
#print axioms Peanlib.ChainTransitiveExact.headImp
#print axioms Peanlib.ChainTransitiveExact.pairIff
#print axioms Peanlib.ChainTransitiveExact.consCases
#print axioms Peanlib.ChainTransitiveExact.forall2Iff
#print axioms Peanlib.ChainTransitiveExact.forall2ConsIff
#print axioms Peanlib.ChainTransitiveExact.forall2AppendOne
