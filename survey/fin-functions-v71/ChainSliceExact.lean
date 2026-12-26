import SliceSublistExact
import PrefixExact
import LastBoundaryExact
import Mathlib.Data.List.Chain
namespace Peanlib.ChainSliceExact
open Peanlib.NatRangeExact Peanlib.PrefixExact Peanlib.SliceSublistExact Peanlib.LastBoundaryExact

theorem tailProof {α:Type u} {R:α→α→Prop} (a:α) (l:List α) (h:(a::l).IsChain R) : l.IsChain R := by
  cases h with
  | singleton=>exact .nil
  | cons_cons _ h=>exact h

theorem leftProof {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) : l.IsChain R := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases l with
    | nil=>exact .singleton _
    | cons b l=>
      cases h with
      | cons_cons hab ht=>exact .cons_cons hab (ih ht)

theorem rightProof {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) : r.IsChain R := by
  induction l with | nil=>exact h | cons a l ih=>exact ih (tailProof a (l++r) h)

theorem takeProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.IsChain R) (n:Nat) : (l.take n).IsChain R :=
  leftProof R (l.take n) (l.drop n) (Eq.mpr (congrArg (List.IsChain R) (splitPA c l n)) h)

theorem dropProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.IsChain R) (n:Nat) : (l.drop n).IsChain R :=
  rightProof R (l.take n) (l.drop n) (Eq.mpr (congrArg (List.IsChain R) (splitPA c l n)) h)

theorem dropLastProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.IsChain R) : l.dropLast.IsChain R := by
  rw [dropLastTake];exact takeProof c R l h _

theorem prefixProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:r.IsChain R) (hp:l.IsPrefix r) : l.IsChain R :=
  Eq.mpr (congrArg (List.IsChain R) (prefixTake c l r hp)) (takeProof c R r h l.length)

theorem suffixProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:r.IsChain R) (hp:l.IsSuffix r) : l.IsChain R := by
  obtain ⟨s,e⟩:=hp
  have he : r.drop s.length=l := by rw [←e];exact dropPrefix s l
  exact Eq.mp (congrArg (List.IsChain R) he) (dropProof c R r h s.length)

theorem infixProof (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:r.IsChain R) (hp:l.IsInfix r) : l.IsChain R := by
  obtain ⟨a,b,e⟩:=hp
  have hs:(l++b).IsSuffix r:=⟨a,(appendAssoc a l b).symm.trans e⟩
  exact prefixProof c R l (l++b) (suffixProof c R (l++b) r h hs) ⟨b,rfl⟩

theorem appendHeads {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) (hl:l≠[]) (hr:r≠[]) : R (l.getLast hl) (r.head hr) := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>cases r with | nil=>exact False.elim (hr rfl) | cons b r=>cases h with | cons_cons hab _=>exact hab
    | cons b l=>
      cases h with
      | cons_cons hab ht=>exact ih ht (fun e=>nomatch e)

theorem appendRels (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) : l.IsChain R ∧ r.IsChain R ∧ ∀ x∈l.getLast?,∀ y∈r.head?,R x y := by
  refine ⟨prefixProof c R l (l++r) h ⟨r,rfl⟩,suffixProof c R r (l++r) h ⟨l,rfl⟩,?_⟩
  intro x hx y hy
  obtain ⟨hl,e⟩:=lastQMem l x hx
  cases r with
  | nil=>exact False.elim (nomatch hy)
  | cons b r=>
    have eq:y=b:=by cases hy;rfl
    exact Eq.mpr (congrArg₂ R e eq) (appendHeads R l (b::r) h hl (fun z=>nomatch z))

theorem appendFrom {α:Type u} (R:α→α→Prop) (l r:List α) (hl:l.IsChain R) (hr:r.IsChain R) (bridge:∀ x∈l.getLast?,∀ y∈r.head?,R x y) : (l++r).IsChain R := by
  induction l with
  | nil=>exact hr
  | cons a l ih=>
    cases l with
    | nil=>
      cases r with
      | nil=>exact .singleton _
      | cons b r=>exact .cons_cons (bridge a rfl b rfl) hr
    | cons b l=>
      cases hl with
      | cons_cons hab ht=>exact .cons_cons hab (ih ht bridge)

theorem appendIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) : (l++r).IsChain R ↔ l.IsChain R ∧ r.IsChain R ∧ ∀ x∈l.getLast?,∀ y∈r.head?,R x y := ⟨appendRels c R l r,fun h=>appendFrom R l r h.1 h.2.1 h.2.2⟩

theorem appendLeft (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) : l.IsChain R := (appendRels c R l r h).1

theorem appendRight (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) : r.IsChain R := (appendRels c R l r h).2.1

theorem appendComplete (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (hl:l.IsChain R) (hr:r.IsChain R) (bridge:∀ x∈l.getLast?,∀ y∈r.head?,R x y) : (l++r).IsChain R := (appendIff c R l r).mpr ⟨hl,hr,bridge⟩

theorem headQEq {α:Type u} (l:List α) (h:l≠[]) : l.head?=some (l.head h) := by cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem appendBoundary (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).IsChain R) (hl:l≠[]) (hr:r≠[]) : R (l.getLast hl) (r.head hr) := by
  apply (appendRels c R l r h).2.2
  · rw [lastQEq l hl];rfl
  · rw [headQEq r hr];rfl

theorem splitCons (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (a:α) : (l++a::r).IsChain R ↔ (l++[a]).IsChain R ∧ (a::r).IsChain R := by
  constructor
  · intro h
    exact ⟨prefixProof c R (l++[a]) (l++a::r) h ⟨r,appendAssoc l [a] r⟩,suffixProof c R (a::r) (l++a::r) h ⟨l,rfl⟩⟩
  · intro h
    have data:=appendRels c R l [a] h.1
    exact appendComplete c R l (a::r) data.1 h.2 data.2.2

theorem splitConsHead (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (a b:α) : (a::(l++b::r)).IsChain R ↔ (a::(l++[b])).IsChain R ∧ (b::r).IsChain R := splitCons c R (a::l) r b

theorem splitDouble (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (a b:α) : (l++a::b::r).IsChain R ↔ (l++[a]).IsChain R ∧ R a b ∧ (b::r).IsChain R := by
  constructor
  · intro h;have res:=(splitCons c R l (b::r) a).mp h
    cases res.2 with | cons_cons hab ht=>exact ⟨res.1,hab,ht⟩
  · intro h;exact (splitCons c R l (b::r) a).mpr ⟨h.1,.cons_cons h.2.1 h.2.2⟩

theorem splitDoubleHead (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (a b d:α) : (a::(l++b::d::r)).IsChain R ↔ (a::(l++[b])).IsChain R ∧ R b d ∧ (d::r).IsChain R := splitDouble c R (a::l) r b d

#print axioms splitCons
#print axioms splitConsHead
#print axioms splitDouble
#print axioms splitDoubleHead
#print axioms appendLeft
#print axioms appendRight
#print axioms appendComplete
#print axioms headQEq
#print axioms appendBoundary
#print axioms tailProof
#print axioms leftProof
#print axioms rightProof
#print axioms takeProof
#print axioms dropProof
#print axioms dropLastProof
#print axioms prefixProof
#print axioms suffixProof
#print axioms infixProof
#print axioms appendHeads
#print axioms appendRels
#print axioms appendFrom
#print axioms appendIff
end Peanlib.ChainSliceExact
