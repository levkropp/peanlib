namespace Peanlib.ScopeListSum
universe u
theorem sortEraseConsCF {α:Type u} [DecidableEq α] (a b:α) (l:List α) :
    (b::l).erase a=if b=a then l else b::l.erase a := by
  change (match decide (b=a) with | true=>l | false=>b::l.erase a)=_
  by_cases h:b=a
  · rw [sortDecideTrue _ h,if_pos h]
  · rw [sortDecideFalse _ h,if_neg h]
theorem sortEraseInsertReflPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [DecidableEq α] [Std.Refl r] (x:α) (l:List α) :
    (List.orderedInsert r x l).erase x=l := by
  induction l with
  | nil=>rw [sortInsertNilPA shift zero r x,sortEraseConsCF,if_pos rfl]
  | cons a l ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r x a
    · rw [if_pos hr,sortEraseConsCF,if_pos rfl]
    · have hn:a≠x:=fun e=>hr (e.symm ▸ Std.Refl.refl x)
      rw [if_neg hr,sortEraseConsCF,if_neg hn,ih]
theorem sortEraseInsertAbsentPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [DecidableEq α] (x:α) (l:List α) (h:x∉l) :
    (List.orderedInsert r x l).erase x=l := by
  induction l with
  | nil=>rw [sortInsertNilPA shift zero r x,sortEraseConsCF,if_pos rfl]
  | cons a l ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r x a
    · rw [if_pos hr,sortEraseConsCF,if_pos rfl]
    · have hn:a≠x:=fun e=>h (e ▸ List.Mem.head l)
      rw [if_neg hr,sortEraseConsCF,if_neg hn,ih (fun hm=>h (List.Mem.tail a hm))]
theorem sortInsertAtFrontPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) (h:∀ b∈l,r a b) :
    List.orderedInsert r a l=a::l := by
  cases l with
  | nil=>exact sortInsertNilPA shift zero r a
  | cons b l=>exact (sortInsertConsPA shift zero r a b l).trans (if_pos (h b (List.Mem.head _)))
theorem sortInsertErasePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [DecidableEq α] [Std.Antisymm r]
    (a:α) (l:List α) (ha:a∈l) (hp:List.Pairwise r l) : List.orderedInsert r a (l.erase a)=l := by
  induction l with
  | nil=>exact False.elim (nomatch ha)
  | cons b l ih=>
    rw [sortEraseConsCF]
    by_cases e:b=a
    · rw [if_pos e]
      subst b
      exact sortInsertAtFrontPA shift zero r a l (fun x hx=>sortHeadRelPA shift unshift zero r a x l hp hx)
    · rw [if_neg e,sortInsertConsPA shift zero]
      have ha':a∈l:=by
        cases (sortConsMemIff a b l).mp ha with
        | inl h=>exact False.elim (e h.symm)
        | inr h=>exact h
      have hr:r b a:=sortHeadRelPA shift unshift zero r b a l hp ha'
      have hn:¬r a b:=fun hab=>e (antisymm hr hab)
      rw [if_neg hn,ih ha' (sortPairTail hp)]
theorem sortSublistTransCF {α:Type u} {l m t:List α} (h:List.Sublist l m) (h':List.Sublist m t) : List.Sublist l t := by
  induction h' generalizing l with
  | slnil=>cases h;exact List.Sublist.slnil
  | cons b h' ih=>exact List.Sublist.cons b (ih h)
  | cons_cons b h' ih=>cases h with
    | cons b h=>exact List.Sublist.cons b (ih h)
    | cons_cons b h=>exact List.Sublist.cons_cons b (ih h)
theorem sortConsSublistInsertPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r]
    (a:α) (l c:List α) (h:List.Sublist c l) (ha:∀ b∈c,r a b) : List.Sublist (a::c) (List.orderedInsert r a l) := by
  induction h with
  | slnil=>rw [sortInsertNilPA shift zero]
  | cons b h ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r a b
    · rw [if_pos hr]
      exact List.Sublist.cons_cons a (List.Sublist.cons b h)
    · rw [if_neg hr]
      exact List.Sublist.cons b (ih ha)
  | cons_cons b h ih=>
    rw [sortInsertConsPA shift zero,if_pos (ha b (List.Mem.head _))]
    exact List.Sublist.cons_cons a (List.Sublist.cons_cons b h)
theorem sortInsertSublistMonoPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [IsTrans α r]
    (x:α) (l t:List α) (hs:List.Sublist l t) (hp:List.Pairwise r t) : List.Sublist (List.orderedInsert r x l) (List.orderedInsert r x t) := by
  induction hs with
  | slnil=>exact List.Sublist.refl _
  | @cons l t b hs ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r x b
    · rw [if_pos hr]
      have hall:∀ a∈l,r x a:=fun a ha=>trans_of r hr (sortHeadRelPA shift unshift zero r b a t hp (sortSublistMem hs ha))
      rw [sortInsertAtFrontPA shift zero r x l hall]
      exact List.Sublist.cons_cons x (List.Sublist.cons b hs)
    · rw [if_neg hr]
      exact List.Sublist.cons b (ih (sortPairTail hp))
  | @cons_cons l t b hs ih=>
    rw [sortInsertConsPA shift zero,sortInsertConsPA shift zero]
    by_cases hr:r x b
    · rw [if_pos hr,if_pos hr]
      exact List.Sublist.cons_cons x (List.Sublist.cons_cons b hs)
    · rw [if_neg hr,if_neg hr]
      exact List.Sublist.cons_cons b (ih (sortPairTail hp))
theorem sortSublistStablePA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r]
    (l c:List α) (hp:List.Pairwise r c) (hs:List.Sublist c l) : List.Sublist c (List.insertionSort r l) := by
  induction hs with
  | slnil=>exact List.Sublist.slnil
  | @cons c l a hs ih=>
    exact sortSublistTransCF (ih hp) (sortInsertSublistPA shift zero r a (List.insertionSort r l))
  | @cons_cons c l a hs ih=>
    cases hp with
    | cons hhead htail=>exact sortConsSublistInsertPA shift zero r a (List.insertionSort r l) c (ih htail) hhead
theorem sortSublistMonoPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (l t:List α) (hs:List.Sublist l t) : List.Sublist (List.insertionSort r l) (List.insertionSort r t) := by
  induction hs with
  | slnil=>exact List.Sublist.slnil
  | @cons l t a hs ih=>exact sortSublistTransCF ih (sortInsertSublistPA shift zero r a (List.insertionSort r t))
  | @cons_cons l t a hs ih=>exact sortInsertSublistMonoPA shift unshift zero r a (List.insertionSort r l) (List.insertionSort r t) ih (sortPairwisePA shift zero r t)
theorem sortSubpermStablePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Antisymm r] [Std.Total r] [IsTrans α r]
    (l c:List α) (hp:List.Pairwise r c) (hs:List.Subperm c l) : List.Sublist c (List.insertionSort r l) := by
  obtain ⟨d,hd,hs'⟩:=hs
  have e:=sortPermUniquePA shift unshift zero r (List.insertionSort r d) c (sortPairwisePA shift zero r d) hp ((sortPermPA shift zero r d).trans hd)
  exact e ▸ sortSublistMonoPA shift unshift zero r d l hs'
theorem sortPairPairwise {α:Type u} (r:α→α→Prop) (a b:α) (h:r a b) : List.Pairwise r [a,b] :=
  List.Pairwise.cons (fun x hx=>by cases hx with | head=>exact h | tail _ hx=>exact False.elim (nomatch hx))
    (List.Pairwise.cons (fun x hx=>False.elim (nomatch hx)) List.Pairwise.nil)
end Peanlib.ScopeListSum
