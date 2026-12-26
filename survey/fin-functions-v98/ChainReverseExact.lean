import ChainSliceExact
import RevzipExact
namespace Peanlib.ChainReverseExact
open Peanlib.NatRangeExact Peanlib.ChainSliceExact Peanlib.RevzipExact Peanlib.LastBoundaryExact Peanlib.PrefixExact

theorem adjacentIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) : l.IsChain R ↔ ∀ {a b p s},l=p++a::b::s→R a b := by
  constructor
  · intro h a b p s e
    exact ((splitDouble c R p s a b).mp (e ▸ h)).2.1
  · intro h
    induction l with
    | nil=>exact .nil
    | cons a l ih=>
      cases l with
      | nil=>exact .singleton _
      | cons b l=>
        exact .cons_cons (h (p:=[]) (s:=l) rfl) (ih (fun {x y p s} e=>h (p:=a::p) (congrArg (List.cons a) e)))

theorem adjacentInfix (c:RangeCert) {α:Type u} (l:List α) : l.IsChain (fun a b=>[a,b].IsInfix l) := by
  apply (adjacentIff c _ l).mpr
  intro a b p s e
  exact ⟨p,s,(Peanlib.PrefixExact.appendAssoc p [a,b] s).trans e.symm⟩

theorem reverseForward (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.IsChain R) : l.reverse.IsChain (fun a b=>R b a) := by
  induction h with
  | nil=>exact .nil
  | singleton a=>exact .singleton _
  | @cons_cons a b l hab ht ih=>
    rw [reverseCons]
    apply appendComplete c (fun a b=>R b a) (b::l).reverse [a] ih (.singleton _)
    intro x hx y hy
    have ex:(b::l).reverse.getLast?=some b := by rw [reverseCons,lastQAppendCons c];rfl
    have hx':x=b:=by rw [ex] at hx;exact Option.some.inj hx.symm
    have hy':y=a:=by exact Option.some.inj hy.symm
    exact Eq.mpr (congrArg₂ R hy' hx') hab

theorem reverseIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) : l.reverse.IsChain R ↔ l.IsChain (fun a b=>R b a) := by
  constructor
  · intro h;have z:=reverseForward c R l.reverse h;rw [reverseReverse] at z;exact z
  · exact reverseForward c (fun a b=>R b a) l

theorem appendOverlap (c:RangeCert) {α:Type u} (R:α→α→Prop) (l m r:List α) (h1:(l++m).IsChain R) (h2:(m++r).IsChain R) (hn:m≠[]) : (l++m++r).IsChain R := by
  have data:=appendRels c R m r h2
  apply appendComplete c R (l++m) r h1 data.2.1
  intro x hx y hy
  exact data.2.2 x (Eq.mp (congrArg (Membership.mem · x) (lastQAppend c l m hn)) hx) y hy

theorem iterateIndex (c:RangeCert) {α:Type u} (f:α→α) (l:List α) (h:l.IsChain (fun x y=>f x=y)) (i:Nat) (hi:i<l.length) : Nat.iterate f i (l.get ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le i) hi⟩)=l.get ⟨i,hi⟩ := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hi)
    | cons a l=>
      cases l with
      | nil=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
      | cons b l=>
        have e:= (adjacentIff c (fun x y=>f x=y) (a::b::l)).mp h (p:=[]) (s:=l) rfl
        change Nat.iterate f i (f a)=(b::l).get ⟨i,Nat.lt_of_succ_lt_succ hi⟩
        rw [e]
        exact ih (b::l) (dropProof c (fun x y=>f x=y) (a::b::l) h 1) (Nat.lt_of_succ_lt_succ hi)

abbrev Boundary {α:Type u} (R:α→α→Prop) (l r:List α) : Prop := ∀ x∈l.getLast?,∀ y∈r.head?,R x y

theorem flattenChain (c:RangeCert) {α:Type u} (R:α→α→Prop) (L:List (List α)) (hn:[]∉L) : L.flatten.IsChain R ↔ (∀ l∈L,l.IsChain R) ∧ L.IsChain (Boundary R) := by
  induction L with
  | nil=>exact ⟨fun _=>⟨(fun _ h=>nomatch h),.nil⟩,fun _=>.nil⟩
  | cons l L ih=>
    have hTail:[]∉L:=fun e=>hn (.tail _ e)
    cases L with
    | nil=>
      change (l++[]).IsChain R ↔ _
      constructor
      · intro h
        have d:=(Peanlib.ChainSliceExact.appendIff c R l []).mp h
        exact ⟨(fun x hx=>by cases hx with | head=>exact d.1 | tail _ hz=>exact False.elim (nomatch hz)),.singleton _⟩
      · intro h
        exact (Peanlib.ChainSliceExact.appendIff c R l []).mpr ⟨h.1 l (.head _),.nil,fun _ _ _ hy=>nomatch hy⟩
    | cons m L=>
      have nm:m≠[]:=fun e=>hn (e.symm ▸ List.Mem.tail l (List.Mem.head L))
      have headEq:(m++L.flatten).head?=m.head? := by cases m with | nil=>exact False.elim (nm rfl) | cons a m=>rfl
      change (l++(m::L).flatten).IsChain R ↔ _
      constructor
      · intro h
        have data:=(appendIff c R l (m::L).flatten).mp h
        have tail:=(ih hTail).mp data.2.1
        have hb:Boundary R l m := by
          intro x hx y hy
          apply data.2.2 x hx y
          change y∈(m++L.flatten).head?
          rw [headEq];exact hy
        refine ⟨?_,.cons_cons hb tail.2⟩
        intro x hx
        cases hx with | head=>exact data.1 | tail _ h=>exact tail.1 x h
      · intro h
        cases h.2 with
        | cons_cons hb ht=>
          have tail:=(ih hTail).mpr ⟨fun x hx=>h.1 x (.tail _ hx),ht⟩
          refine appendComplete c R l (m::L).flatten (h.1 l (.head _)) tail ?_
          intro x hx y hy
          apply hb x hx y
          change y∈(m++L.flatten).head? at hy
          rw [headEq] at hy
          exact hy

#print axioms flattenChain
#print axioms iterateIndex
#print axioms adjacentIff
#print axioms adjacentInfix
#print axioms reverseForward
#print axioms reverseIff
#print axioms appendOverlap
end Peanlib.ChainReverseExact
