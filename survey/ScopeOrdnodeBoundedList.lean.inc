namespace Peanlib.OrdnodeBounded
open Ordnode Peanlib.OrdnodeTraverse Peanlib.ScopeListSum
universe u

theorem chainSplitCF {α:Type u} [Preorder α] (lo:Option α) (l:List α) (x:α) (r:List α) (hi:Option α) :
    chainBoundsCF lo (l++x::r) hi ↔ chainBoundsCF lo l (some x) ∧ chainBoundsCF (some x) r hi := by
  induction l generalizing lo with
  | nil=>exact Iff.rfl
  | cons a l ih=>
    change (boundPairCF lo (some a) ∧ chainBoundsCF (some a) (l++x::r) hi) ↔
      (boundPairCF lo (some a) ∧ chainBoundsCF (some a) l (some x)) ∧ chainBoundsCF (some x) r hi
    exact ⟨fun h=>⟨⟨h.1,((ih _).mp h.2).1⟩,((ih _).mp h.2).2⟩,fun h=>⟨h.1.1,(ih _).mpr ⟨h.1.2,h.2⟩⟩⟩

theorem boundedListPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) :
    boundedCF t lo hi↔chainBoundsCF lo t.toList hi := by
  induction t generalizing lo hi with
  | nil=>cases lo <;> cases hi <;> exact Iff.rfl
  | node s l x r ihl ihr=>
    rw [toListNodePA c]
    change (boundedCF l lo (some x) ∧ boundedCF r (some x) hi) ↔ chainBoundsCF lo (l.toList++x::r.toList) hi
    exact ⟨fun h=>(chainSplitCF lo l.toList x r.toList hi).mpr ⟨(ihl lo (some x)).mp h.1,(ihr (some x) hi).mp h.2⟩,
      fun h=>let p:=(chainSplitCF lo l.toList x r.toList hi).mp h;⟨(ihl lo (some x)).mpr p.1,(ihr (some x) hi).mpr p.2⟩⟩

theorem chainWeakLeftCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : chainBoundsCF none l hi := by
  cases l with
  | nil=>exact ⟨⟩
  | cons a l=>exact ⟨⟨⟩,h.2⟩

theorem chainWeakRightCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : chainBoundsCF lo l none := by
  induction l generalizing lo with
  | nil=>cases lo <;> exact ⟨⟩
  | cons a l ih=>exact ⟨h.1,ih (some a) h.2⟩

theorem chainMonoLeftCF {α:Type u} [Preorder α] (l:List α) (hi:Option α) {x y:α} (e:x≤y) (h:chainBoundsCF (some y) l hi) : chainBoundsCF (some x) l hi := by
  cases l with
  | nil=>cases hi with | none=>exact ⟨⟩ | some z=>exact lt_of_le_of_lt e h
  | cons a l=>exact ⟨lt_of_le_of_lt e h.1,h.2⟩

theorem chainMonoRightCF {α:Type u} [Preorder α] (l:List α) (lo:Option α) {x y:α} (e:x≤y) (h:chainBoundsCF lo l (some x)) : chainBoundsCF lo l (some y) := by
  induction l generalizing lo with
  | nil=>cases lo with | none=>exact ⟨⟩ | some z=>exact lt_of_lt_of_le h e
  | cons a l ih=>exact ⟨h.1,ih (some a) h.2⟩

theorem chainEndpointsCF {α:Type u} [Preorder α] (l:List α) (x y:α) (h:chainBoundsCF (some x) l (some y)) : x<y := by
  induction l generalizing x with
  | nil=>exact h
  | cons a l ih=>exact lt_trans h.1 (ih a h.2)

theorem chainToNilCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : boundPairCF lo hi := by
  cases lo with
  | none=>exact ⟨⟩
  | some x=>cases hi with
    | none=>exact ⟨⟩
    | some y=>exact chainEndpointsCF l x y h

theorem chainMemLtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo:Option α) (x:α) (h:chainBoundsCF lo l (some x)) (a:α) (hm:a∈l) : a<x := by
  induction l generalizing lo with
  | nil=>nomatch hm
  | cons b l ih=>
    rcases (basicConsMemPA (trShift c) (trUnshift c) (trZero c) a b l).mp hm with e|hm
    · exact e.symm ▸ chainEndpointsCF l b x h.2
    · exact ih (some b) h.2 hm

theorem chainMemGtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (hi:Option α) (x:α) (h:chainBoundsCF (some x) l hi) (a:α) (hm:a∈l) : x<a := by
  induction l generalizing x with
  | nil=>nomatch hm
  | cons b l ih=>
    rcases (basicConsMemPA (trShift c) (trUnshift c) (trZero c) a b l).mp hm with e|hm
    · exact e.symm ▸ h.1
    · exact lt_trans h.1 (ih b h.2 hm)

theorem chainOfLtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (x:α) (h:chainBoundsCF lo l hi) (g:boundPairCF lo (some x)) (hall:∀ a,a∈l→a<x) : chainBoundsCF lo l (some x) := by
  induction l generalizing lo with
  | nil=>exact g
  | cons a l ih=>
    have mem:=basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l
    exact ⟨h.1,ih (some a) h.2 (hall a (mem.mpr (Or.inl rfl))) (fun b hb=>hall b ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) b a l).mpr (Or.inr hb)))⟩

theorem chainOfGtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (x:α) (h:chainBoundsCF lo l hi) (g:boundPairCF (some x) hi) (hall:∀ a,a∈l→x<a) : chainBoundsCF (some x) l hi := by
  cases l with
  | nil=>exact g
  | cons a l=>exact ⟨hall a ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l).mpr (Or.inl rfl)),h.2⟩
end Peanlib.OrdnodeBounded
