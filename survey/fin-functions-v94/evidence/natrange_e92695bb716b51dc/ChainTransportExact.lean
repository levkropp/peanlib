import ChainReverseExact
namespace Peanlib.ChainTransportExact
set_option linter.unusedVariables false
open Peanlib.NatRangeExact Peanlib.ChainSliceExact Peanlib.ChainReverseExact

theorem memAppendRight {α:Type u} (p:List α) {a:α} {s:List α} (h:a∈s) : a∈p++s := by
  induction p with | nil=>exact h | cons b p ih=>exact .tail b ih
theorem memTail {α:Type u} {a:α} (l:List α) (h:a∈l.tail) : a∈l := by
  cases l with | nil=>exact False.elim (nomatch h) | cons b l=>exact .tail b h
theorem adjacentMembers {α:Type u} (a b:α) (p s:List α) : a∈p++a::b::s ∧ b∈(p++a::b::s).tail := by
  refine ⟨memAppendRight p (.head _),?_⟩
  cases p with | nil=>exact .head _ | cons x p=>exact memAppendRight p (.tail _ (.head _))
theorem impTail (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b, a∈l→b∈l.tail→R a b→S a b) (h:l.IsChain R) : l.IsChain S := by
  apply (adjacentIff c S l).mpr
  intro a b p s e
  have hm:=adjacentMembers a b p s
  exact H a b (Eq.mp (congrArg (fun x:List α=>a∈x) e.symm) hm.1)
    (Eq.mp (congrArg (fun x:List α=>b∈x.tail) e.symm) hm.2)
    ((adjacentIff c R l).mp h e)
theorem impMem (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b, a∈l→b∈l→R a b→S a b) (h:l.IsChain R) : l.IsChain S :=
  impTail c R S l (fun a b ha hb=>H a b ha (memTail l hb)) h
theorem impRel (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b,R a b→S a b) (h:l.IsChain R) : l.IsChain S :=
  impTail c R S l (fun a b _ _=>H a b) h
theorem iffTail (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b,a∈l→b∈l.tail→(R a b↔S a b)) : l.IsChain R↔l.IsChain S :=
  ⟨impTail c R S l (fun a b ha hb=>(H a b ha hb).mp),
   impTail c S R l (fun a b ha hb=>(H a b ha hb).mpr)⟩
theorem iffMem (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b,a∈l→b∈l→(R a b↔S a b)) : l.IsChain R↔l.IsChain S :=
  iffTail c R S l (fun a b ha hb=>H a b ha (memTail l hb))
theorem iffRel (c:RangeCert) {α:Type u} (R S:α→α→Prop) (l:List α)
    (H:∀ a b,R a b↔S a b) : l.IsChain R↔l.IsChain S :=
  iffTail c R S l (fun a b _ _=>H a b)
theorem iffMemSelf (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) :
    l.IsChain R↔l.IsChain (fun a b=>a∈l∧b∈l∧R a b) :=
  iffMem c R _ l (fun a b ha hb=>⟨fun h=>⟨ha,hb,h⟩,fun h=>h.2.2⟩)
theorem iffTailSelf (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) :
    l.IsChain R↔l.IsChain (fun a b=>a∈l∧b∈l.tail∧R a b) :=
  iffTail c R _ l (fun a b ha hb=>⟨fun h=>⟨ha,hb,h⟩,fun h=>h.2.2⟩)
theorem headRel (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α) (l:List α)
    (h:(a::b::l).IsChain R) : R a b := (adjacentIff c R (a::b::l)).mp h (p:=[]) (s:=l) rfl
theorem chainTail (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α)
    (h:l.IsChain R) : l.tail.IsChain R := by
  cases l with | nil=>exact .nil | cons a l=>exact dropProof c R (a::l) h 1
theorem mapIff (c:RangeCert) {α:Type u} {β:Type v} (S:β→β→Prop)
    (f:α→β) (l:List α) : (l.map f).IsChain S↔l.IsChain (fun a b=>S (f a) (f b)) := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>.nil⟩
  | cons a l ih=>
    cases l with
    | nil=>exact ⟨fun _=>.singleton _,fun _=>.singleton _⟩
    | cons b l=>
      constructor
      · intro h
        exact .cons_cons (headRel c S (f a) (f b) (l.map f) h) (ih.mp (chainTail c S ((a::b::l).map f) h))
      · intro h
        exact .cons_cons (headRel c _ a b l h) (ih.mpr (chainTail c _ (a::b::l) h))
theorem pmapIff (c:RangeCert) {α:Type u} {β:Type v} (S:β→β→Prop) {p:α→Prop}
    (f:∀ a,p a→β) (l:List α) (hl:∀ a∈l,p a) :
    (l.pmap f hl).IsChain S↔l.IsChain (fun a b=>∃ ha hb,S (f a ha) (f b hb)) := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>.nil⟩
  | cons a l ih=>
    cases l with
    | nil=>exact ⟨fun _=>.singleton _,fun _=>.singleton _⟩
    | cons b l=>
      let ha:=hl a (.head _)
      let hb:=hl b (.tail _ (.head _))
      let hta:∀ x∈b::l,p x:=fun x hx=>hl x (.tail _ hx)
      let htb:∀ x∈l,p x:=fun x hx=>hta x (.tail _ hx)
      constructor
      · intro h
        change (f a ha::f b hb::l.pmap f htb).IsChain S at h
        exact .cons_cons ⟨ha,hb,headRel c S (f a ha) (f b hb) (l.pmap f htb) h⟩
          ((ih hta).mp (chainTail c S _ h))
      · intro h
        change (f a ha::f b hb::l.pmap f htb).IsChain S
        obtain ⟨hh1,hh2,hrel⟩:=headRel c _ a b l h
        exact .cons_cons hrel ((ih hta).mpr (chainTail c _ _ h))
theorem consPmapIff (c:RangeCert) {α:Type u} {β:Type v} (S:β→β→Prop) {p:α→Prop}
    (f:∀ a,p a→β) (a:α) (l:List α) (ha:p a) (hl:∀ x∈l,p x) :
      (f a ha::l.pmap f hl).IsChain S↔(a::l).IsChain (fun x y=>∃ hx hy,S (f x hx) (f y hy)) := by
  let hh:∀ x∈a::l,p x:=fun x hx=>by cases hx with | head=>exact ha | tail _ hx=>exact hl x hx
  exact pmapIff c S f (a::l) hh
theorem pmapOfChain (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop)
    {p:α→Prop} (f:∀ a,p a→β) (l:List α) (hl:∀ x∈l,p x)
    (H:∀ a b ha hb,R a b→S (f a ha) (f b hb)) (h:l.IsChain R) : (l.pmap f hl).IsChain S :=
  (pmapIff c S f l hl).mpr (impMem c R _ l (fun a b ma mb h=>⟨hl a ma,hl b mb,H a b (hl a ma) (hl b mb) h⟩) h)
theorem chainOfPmap (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop)
    {p:α→Prop} (f:∀ a,p a→β) (l:List α) (hl:∀ x∈l,p x)
    (H:∀ a b ha hb,S (f a ha) (f b hb)→R a b) (h:(l.pmap f hl).IsChain S) : l.IsChain R :=
  impRel c _ R l (fun a b ⟨ha,hb,hr⟩=>H a b ha hb hr) ((pmapIff c S f l hl).mp h)
theorem consPmapOfChain (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop)
    {p:α→Prop} (f:∀ a,p a→β) (a:α) (l:List α) (ha:p a) (hl:∀ x∈l,p x)
    (H:∀ a b ha hb,R a b→S (f a ha) (f b hb)) (h:(a::l).IsChain R) : (f a ha::l.pmap f hl).IsChain S := by
  let hh:∀ x∈a::l,p x:=fun x hx=>by cases hx with | head=>exact ha | tail _ hx=>exact hl x hx
  exact pmapOfChain c R S f (a::l) hh H h
theorem chainOfConsPmap (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop)
    {p:α→Prop} (f:∀ a,p a→β) (a:α) (l:List α) (ha:p a) (hl:∀ x∈l,p x)
    (H:∀ a b ha hb,S (f a ha) (f b hb)→R a b) (h:(f a ha::l.pmap f hl).IsChain S) : (a::l).IsChain R :=
  impRel c _ R (a::l) (fun x y ⟨hx,hy,hr⟩=>H x y hx hy hr) ((consPmapIff c S f a l ha hl).mp h)

end Peanlib.ChainTransportExact
#print axioms Peanlib.ChainTransportExact.impTail
#print axioms Peanlib.ChainTransportExact.impMem
#print axioms Peanlib.ChainTransportExact.impRel
#print axioms Peanlib.ChainTransportExact.iffTail
#print axioms Peanlib.ChainTransportExact.iffMem
#print axioms Peanlib.ChainTransportExact.iffRel
#print axioms Peanlib.ChainTransportExact.iffMemSelf
#print axioms Peanlib.ChainTransportExact.iffTailSelf
#print axioms Peanlib.ChainTransportExact.chainTail
#print axioms Peanlib.ChainTransportExact.mapIff
#print axioms Peanlib.ChainTransportExact.pmapIff
#print axioms Peanlib.ChainTransportExact.consPmapIff
#print axioms Peanlib.ChainTransportExact.pmapOfChain
#print axioms Peanlib.ChainTransportExact.chainOfPmap

#print axioms Peanlib.ChainTransportExact.consPmapOfChain
#print axioms Peanlib.ChainTransportExact.chainOfConsPmap
